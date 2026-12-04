import asyncio
import base64
from datetime import datetime
from difflib import SequenceMatcher
import gzip
import json
import os
import random
import re
import string
import subprocess
import sys
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree as ET
from xml.dom import minidom

import pandas as pd
from playwright.async_api import async_playwright
from PyQt6.QtCore import QThread, QTimer, Qt, pyqtSignal
from PyQt6.QtGui import QFont
from PyQt6.QtWidgets import (
    QApplication,
    QCheckBox,
    QComboBox,
    QDialog,
    QDoubleSpinBox,
    QFileDialog,
    QGridLayout,
    QGroupBox,
    QHBoxLayout,
    QLabel,
    QLineEdit,
    QMainWindow,
    QMessageBox,
    QProgressBar,
    QPushButton,
    QScrollArea,
    QSpinBox,
    QTableWidget,
    QTableWidgetItem,
    QTabWidget,
    QTextEdit,
    QVBoxLayout,
    QWidget,
)

SETTINGS_FILE = "hb_bot_settings.json"
HB_CATEGORIES_FILE = "hb_categories.json"
HB_ATTRIBUTES_FILE = "hb_category_attributes.json"
TRACKING_HISTORY_FILE = "hb_tracking_history.json"
DEFAULT_INTEGRATOR_FILE = "integrator.json"

CAMPAIGN_AND_SELLER_STOPWORDS = {
    "bedava",
    "ücretsiz",
    "hediyeli",
    "kampanya",
    "firsat",
    "fırsat",
    "meridian",
    "retail",
    "elida",
    "elite",
    "prime",
    "revolition",
    "center",
    "schiller",
    "kaffee",
    "sep",
    "deneme",
    "test",
    "genel",
    "marka",
    "markasız",
    "markasiz",
    "generic",
    "other",
    "diğer",
    "diger",
}

TURKISH_LOWER_MAP = str.maketrans(
    "ABCÇDEFGĞHIİJKLMNOÖPRSŞTUÜVYZ",
    "abcçdefgğhıijklmnoöprsştuüvyz",
)
TURKISH_UPPER_MAP = str.maketrans(
    "abcçdefgğhıijklmnoöprsştuüvyz",
    "ABCÇDEFGĞHIİJKLMNOÖPRSŞTUÜVYZ",
)


def tr_lower(text: str) -> str:
  return (text or "").translate(TURKISH_LOWER_MAP).lower()


def tr_upper(text: str) -> str:
  return (text or "").translate(TURKISH_UPPER_MAP).upper()


def title_case_tr(text: str) -> str:
  words = re.split(r"\s+", (text or "").strip())
  out = []
  for w in words:
    if not w:
      continue
    if len(w) == 1:
      out.append(tr_upper(w))
    else:
      out.append(tr_upper(w[0]) + tr_lower(w[1:]))
  return " ".join(out)


def generate_valid_ean13(prefix: str = "868") -> str:
  digits = re.sub(r"\D", "", prefix or "868")[:12]
  while len(digits) < 12:
    digits += str(random.randint(0, 9))
  body = digits[:12]
  s = sum(int(ch) * (1 if i % 2 == 0 else 3) for i, ch in enumerate(body))
  return body + str((10 - (s % 10)) % 10)


def is_valid_ean13(barcode: str) -> bool:
  clean = re.sub(r"\s+", "", str(barcode or ""))
  if not re.fullmatch(r"\d{13}", clean):
    return False
  s = sum(int(ch) * (1 if i % 2 == 0 else 3) for i, ch in enumerate(clean[:12]))
  return int(clean[12]) == ((10 - (s % 10)) % 10)


def clean_extracted_brand_name(raw_brand: str) -> str:
  text = re.sub(r"<[^>]+>|https?://\S+|www\.\S+", " ", str(raw_brand or "")).strip()
  if not text:
    return ""
  if tr_lower(text) == "belirtilmemiş":
    return "Belirtilmemiş"
  patterns = [
      r"^\s*marka\s*[:：\-]?\s*",
      r"^\s*brand\s*[:：\-]?\s*",
      r"^\s*mağazası\s*:\s*",
      r"\s*mağazasını\s+ziyaret\s+edin.*$",
      r"\s*markasını\s+ziyaret\s+edin.*$",
      r"\s*visit\s+the\s+.*?\s+store.*$",
      r"\s*brand\s*:\s*",
  ]
  for pat in patterns:
    text = re.sub(pat, " ", text, flags=re.IGNORECASE).strip()

  low_all = tr_lower(text)
  if low_all in {
      "genel marka",
      "genel",
      "marka",
      "markasız",
      "markasiz",
      "bilinmiyor",
      "yok",
      "none",
      "null",
  }:
    return ""

  tokens = []
  for tok in re.split(r"\s+", text):
    t_clean = tok.strip(".,;:|/\\()[]{}\"'")
    if not t_clean:
      continue
    if tr_lower(t_clean) in CAMPAIGN_AND_SELLER_STOPWORDS:
      continue
    tokens.append(t_clean)

  if not tokens:
    return ""

  formatted = []
  for tok in tokens[:4]:
    if re.search(r"[A-Za-zÇĞİÖŞÜçğıöşü]", tok) and re.search(r"\d", tok):
      formatted.append(tr_upper(tok))
    elif tok.isupper() and len(tok) <= 6:
      formatted.append(tr_upper(tok))
    else:
      formatted.append(title_case_tr(tok))

  candidate = " ".join(formatted).strip()[:80]
  if tr_lower(candidate) in {"genel marka", "genel", "marka"}:
    return ""
  return candidate


def format_brand_rule_compliant(
    raw_brand: str, fallback: str = "Belirtilmemiş"
) -> str:
  cleaned = clean_extracted_brand_name(raw_brand)
  if cleaned:
    return cleaned
  fb_clean = clean_extracted_brand_name(fallback)
  if fb_clean:
    return fb_clean
  return "Belirtilmemiş"


def format_product_title_rule_compliant(
    raw_title: str, brand: str = "", fallback_sku: str = ""
) -> str:
  cleaned = re.sub(r"<[^>]+>|https?://\S+|www\.\S+", " ", raw_title or "")
  cleaned = re.sub(
      r"(\d+)\s+(kg|cm|mm|ml|gr|g|lt|adet)\b",
      lambda m: f"{m.group(1)}{m.group(2).lower()}",
      cleaned,
      flags=re.IGNORECASE,
  )
  tokens = re.findall(r"[A-Za-zÇĞİÖŞÜçğıöşü0-9\-+/.,%’']+", cleaned)
  filtered = []
  for tok in tokens:
    stripped = tok.strip("-.,")
    low = tr_lower(stripped)
    if not stripped or low in CAMPAIGN_AND_SELLER_STOPWORDS:
      continue
    if re.search(r"[A-Za-zÇĞİÖŞÜçğıöşü]", stripped) and re.search(r"\d", stripped):
      filtered.append(tr_upper(stripped))
    elif re.fullmatch(r"\d+(?:[.,]\d+)?", stripped):
      filtered.append(stripped.replace(",", "."))
    else:
      filtered.append(title_case_tr(stripped))

  body = " ".join(filtered).strip()
  clean_brand = format_brand_rule_compliant(brand, fallback="")
  if (
      clean_brand
      and tr_lower(clean_brand) != "belirtilmemiş"
      and not tr_lower(body).startswith(tr_lower(clean_brand))
  ):
    body = f"{clean_brand} {body}".strip()
  if not body:
    body = f"Ürün {fallback_sku}".strip()
  return re.sub(r"\bgenel\s+marka\b", "", body, flags=re.IGNORECASE).strip()[
      :200
  ]


def format_product_description_rule_compliant(
    raw_desc: str,
    title: str,
    brand: str,
    warranty_period: str = "24 Ay",
    color: str = "Standart",
    material: str = "Standart Malzeme",
    dimensions: str = "Belirtilmemiş",
) -> str:
  clean_text = re.sub(r"<[^>]+>", " ", raw_desc or "")
  clean_text = re.sub(r"https?://\S+|www\.\S+", "", clean_text)
  clean_text = re.sub(
      r"\bgenel\s+marka\b", "", clean_text, flags=re.IGNORECASE
  )
  clean_text = re.sub(r"\s+", " ", clean_text).strip()
  if not clean_text:
    clean_text = (
        f"{title} kaliteli malzeme ve standart kullanım özellikleriyle"
        " sunulmaktadır."
    )
  paragraphs = [
      f"Ürün Adı: {title}",
      f"Marka: {brand}",
      f"Renk: {color}",
      f"Materyal: {material}",
      f"Ölçü / Ebat: {dimensions}",
      f"Garanti Süresi: {warranty_period}",
      f"Ürün Açıklaması ve Özellikler: {clean_text}",
      "Kutu İçeriği: 1 Adet Ürün (Standart Fabrika Paketi)",
  ]
  return "\n\n".join(paragraphs)


def normalize_cat_text(text: str) -> str:
  norm = unicodedata.normalize("NFKC", text or "").strip()
  norm = tr_lower(norm)
  norm = (
      norm.replace("ı", "i")
      .replace("ğ", "g")
      .replace("ü", "u")
      .replace("ş", "s")
      .replace("ö", "o")
      .replace("ç", "c")
  )
  norm = re.sub(r"[^\w\s/>&|-]+", " ", norm)
  return re.sub(r"\s+", " ", norm).strip()


RAW_POOL_SEED = [
    (80842015, "3D Baski Parcalar"),
    (60004528, "3D Gozluk"),
    (80322000, "3D Kalemler"),
    (60008975, "3D Yazicilar"),
    (60005119, "5G Router"),
    (13007266, "Abajur"),
    (80785004, "Akaryakit ve Oto Paketleri"),
    (60002721, "Akil Oyunlari"),
    (60004670, "Akilli Bileklik"),
    (80747000, "Akilli Gozlukler"),
    (60001377, "Akilli Kilit Elektronik Gecis Sistemleri"),
    (60005067, "Akilli Oyuncaklar"),
    (60004529, "Akilli TV Aksesuarlari"),
    (25008413, "Aksesuar Setleri"),
    (60003708, "Aksesuarlar"),
    (80162060, "Aksesuarlar 1"),
    (60005631, "Aksesuarlar 2"),
    (22018092, "Aksiyon Kamera"),
    (80857395, "Aksiyon Kamera Aksesuarlari"),
    (13003091, "Akulu Vidalama"),
    (20029254, "Alarm"),
    (162051, "Alarm Sistemleri"),
    (60002531, "Anahtarliklar"),
    (60005201, "Android Telefonlar"),
    (234329, "Ankastre Setler"),
    (13006543, "Aplik"),
    (80856004, "Aritma Cihazi Pompasi"),
    (80856005, "Aritma Cihazi Tanki"),
    (80856003, "Aritma Muslugu"),
    (60005699, "Arka Canta"),
    (60000220, "Armaturler"),
    (13003223, "Avize"),
    (80719000, "Aydinlatma Aksesuarlari"),
    (60005112, "Bahce Masa Ustu Aydinlatma"),
    (60005123, "Bahce Yol Aydinlatmasi"),
    (18021944, "Banyo Aspiratoru"),
    (60004591, "Banyo Aydinlatma"),
    (18021947, "Banyo Bataryasi"),
    (457065, "Banyo Mobilya"),
    (60008827, "Batarya"),
    (305668, "Bebek Arabasi"),
    (60002069, "Bebek Arabasi Aksesuarlari"),
    (80405003, "Bel Cantasi"),
    (60005511, "Beyaz Esya Paketi"),
    (60003776, "Biblo"),
    (22003, "Blender"),
    (60004557, "Bluetooth Hoparlor"),
    (319, "Bluetooth Urunler"),
    (80162057, "Buhar Kazanli Utu"),
    (231596, "Buharli Pisiriciler"),
    (80160034, "Buharli Temizleyici"),
    (80162056, "Buharli Utu"),
    (22156, "Bulasik Makineleri"),
    (80857514, "Cam Silme Robotu"),
    (25008407, "Cocuk Kol Saatleri"),
    (60005008, "Cok Amacli Dolap"),
    (102820, "Coklu Depolama Unitesi NAS"),
    (60002912, "Cop Kovalari"),
    (60008837, "Dahili Klavye"),
    (60006948, "Dekoratif Sabunlar"),
    (13003089, "Dekupaj Testere"),
    (26012112, "Deodorant"),
    (33000343, "Diger Oyun Konsollari"),
    (60002300, "Diger Telefon Aksesuarlari"),
    (60005204, "Diger Telefonlar"),
    (248, "Dijital Fotograf Makineleri"),
    (80160032, "Dikey Supurge"),
    (162152, "Dikis Makinalari"),
    (162153, "Dikis Makinasi Aksesuarlari"),
    (98, "Dizustu Bilgisayar Laptop"),
    (80562181, "Dokunmatik Pos PC"),
    (60006033, "Drone Multikopter"),
    (80438115, "Drone Yedek Parcalari"),
    (18021948, "Dus Bataryasi"),
    (18042736, "Duvar Kagitlari"),
    (60007237, "DVR Kayit Cihazi"),
    (80256006, "Ek Guvence Paketleri"),
    (22009, "Ekmek Kizarticilar"),
    (22276, "Ekmek Yapma Makinesi"),
    (60008834, "Ekran LCD Panel"),
    (60008826, "Ekran LCD Panel 1"),
    (80545011, "Ekran Karti Aksesuarlari"),
    (60008836, "Ekran Mentesesi"),
    (80856048, "El Sanatlari"),
    (80857587, "Elektrikli El Aletleri Yedek Parcalari"),
    (22013, "Elektrikli Izgara Barbeku"),
    (80168015, "Elektrikli Mutfak Aleti Yedek Parca Aksesuarlari"),
    (80677058, "Elektronik Devre Elemanlari"),
    (60005528, "Endustriyel Mutfak Gerecleri"),
    (60003096, "Endustriyel Mutfak Urunleri"),
    (1123164, "Erkek Gunes Gozlugu"),
    (25008404, "Erkek Kol Saatleri"),
    (60003707, "Espresso Cappuccino Kahve Makineleri"),
    (119, "Ethernet Kartlar"),
    (60004289, "Eviye"),
    (60002654, "Fener"),
    (60006149, "Filmli Fotograf Makineleri"),
    (60002915, "Firca ve Moplar"),
    (22016, "Firinlar"),
    (639, "Firewire Urunleri"),
    (60005841, "Fotograf Albumleri"),
    (60008974, "Fotograf Yazicisi"),
    (60004743, "GPS Navigasyon"),
    (161837, "Guvenlik Kamerasi"),
    (111161, "Hafiza Kartlari"),
    (17793, "Hali Yikama Makinasi"),
    (80770002, "Ham Madde"),
    (80162058, "Hava Temizleme Cihazi"),
    (80561022, "Hazir Sistem"),
    (813, "Hdd Kasalari"),
    (80857387, "Hizmetler"),
    (60005520, "Ilginc Urunler"),
    (60005202, "iPhone iOS Telefonlar"),
    (2699, "Kablolar"),
    (1123163, "Kadin Gunes Gozlugu"),
    (25008405, "Kadin Kol Saatleri"),
    (237199, "Kahve Degirmeni Ogutuculer"),
    (60004624, "Kapsul Kahve Makineleri"),
    (60008835, "Kasa Kasa Parcalari"),
    (80433054, "Kisisel Bakim Tiras Makinesi Yedek Parcalari"),
    (162876, "Kisisel Guvenlik Ekipmanlari"),
    (60006949, "Kisiye Ozel Dekoratif Urunler"),
    (516324, "Klasik Telefonlar"),
    (112970, "Klavye Aksesuarlari"),
    (18021930, "Klozet"),
    (18021958, "Klozet Kapagi"),
    (60005206, "Koleksiyon Figur"),
    (25008463, "Kostekli Cep Saatleri"),
    (153223, "Kurutma Makineleri"),
    (10283, "Kutu Oyunlari"),
    (60004458, "Lavabo"),
    (34, "Masaustu Bilgisayar"),
    (16004, "Masaustu Telefonlar"),
    (13003095, "Matkap"),
    (60004516, "Menzil Arttirici"),
    (22020, "Meyve Sikicilari"),
    (60003253, "Miknatislar"),
    (22021, "Mikrodalga Firinlar"),
    (111001, "Mini Masaustu"),
    (98499, "Monitor Aksesuarlari"),
    (116465, "Monitor PC All in One"),
    (60005708, "Motosiklet ATV Cantalari"),
    (60005692, "Motosiklet Lastik Tamir Urunleri"),
    (60005642, "Motosiklet Sele Pedi Airhawk"),
    (52, "Mouse"),
    (29, "Mouse Pad"),
    (9181, "Mp3 Player"),
    (18021318, "Mum Kokular"),
    (18021949, "Mutfak Eviye Bataryasi"),
    (80162059, "Nem Alma Cihazi"),
    (1204865, "Nitrolu Arabalar"),
    (60002913, "Oda Kokulari"),
    (60005124, "Ofis Sarf Tuketim Malzemeleri"),
    (80664020, "Oto Servis Ekipmanlari"),
    (80495071, "Otomobil"),
    (60002196, "Pazar Arabalari"),
    (60001052, "Pil ve Sarj Cihazlari"),
    (18021956, "Pisuvar Muslugu"),
    (60003114, "Pratik Ev Gerecleri"),
    (1201902, "Puzzlelar"),
    (14003285, "RC Arac Ekipmanlari"),
    (60001094, "RC Tanklar"),
    (80160033, "Robot Supurge"),
    (22008, "Rondolar"),
    (18021371, "Samdan Mumluk"),
    (80805004, "Sanayi Makineleri"),
    (159445, "Sarjli Supurge"),
    (13003105, "Sarjli Tornavida"),
    (103913, "Ses Kayit Cihazlari"),
    (80448051, "Simulasyon Aksesuarlari"),
    (80405004, "Sirt cantasi"),
    (114814, "SSD Solid State Drive"),
    (13003364, "Su Aritma Cihazi"),
    (80856002, "Su Aritma Filtresi"),
    (22027, "Su Isiticilar"),
    (236214, "Su Sebili"),
    (18021952, "Su Tasarruf Aparati"),
    (80160031, "Sulu Supurge"),
    (17712, "Supurge Aksesuarlari"),
    (3008012, "Tablet"),
    (111885, "Tasinabilir Disk Aksesuarlari"),
    (100225, "Tasinabilir Disk"),
    (232541, "Tavalar"),
    (60000666, "Tavan Vantilatoru ve Fanlar"),
    (163192, "Televizyon LED Ekran"),
    (16005, "Telsiz Telefonlar"),
    (236712, "Termoslar"),
    (460269, "Tesisat Malzemeleri"),
    (80160029, "Toz Torbali Supurge"),
    (60006398, "Turk Kahvesi Makineleri"),
    (60008833, "Tus Takimi"),
    (80788007, "TV Montaj"),
    (60000375, "Unisex Gunes Gozlugu"),
    (25008406, "Unisex Kol Saatleri"),
    (970, "Usb Bellek"),
    (153271, "Utu Masalari ve Aksesuarlari"),
    (155057, "Uydu Alicilari"),
    (157396, "Uzaktan Kumandalar"),
    (17076, "Video Kameralar"),
    (103939, "Wireless Adaptor"),
    (60005701, "Yan Canta"),
    (80369001, "Yazici Yedek Parca Aksesuarlari"),
    (60005020, "Yilbasi Agac Susleri"),
    (60003891, "Yilbasi Aydinlatma"),
    (60003929, "Yilbasi Dekorlari"),
    (17003942, "Yumurta Pisirme Cihazlari"),
]


def get_embedded_categories() -> list[dict]:
  out = []
  for cid, name in RAW_POOL_SEED:
    out.append({
        "id": int(cid),
        "name": str(name),
        "path": str(name),
        "norm_name": normalize_cat_text(name),
        "norm_path": normalize_cat_text(name),
    })
  return out


def save_hb_categories_pool(
    categories: list[dict], cache_path: str = HB_CATEGORIES_FILE
) -> str:
  abs_cache = os.path.abspath(cache_path)
  dedup: dict[int, dict] = {}
  for item in get_embedded_categories() + list(categories or []):
    if not isinstance(item, dict):
      continue
    raw_id = item.get("id") or item.get("categoryId")
    if not str(raw_id or "").strip().isdigit():
      continue
    cid = int(str(raw_id).strip())
    name = str(item.get("name") or item.get("categoryName") or "").strip()
    if not name:
      continue
    path = str(item.get("path") or item.get("fullPath") or name).strip()
    dedup[cid] = {
        "id": cid,
        "name": name,
        "path": path,
        "norm_name": normalize_cat_text(name),
        "norm_path": normalize_cat_text(path),
    }
  out_list = list(dedup.values())
  with open(abs_cache, "w", encoding="utf-8") as f:
    json.dump(out_list, f, ensure_ascii=False, indent=2)
  return abs_cache


def load_hb_categories(cache_path: str = HB_CATEGORIES_FILE) -> list[dict]:
  base_map = {int(c["id"]): dict(c) for c in get_embedded_categories()}
  if os.path.exists(cache_path):
    try:
      with open(cache_path, "r", encoding="utf-8") as f:
        data = json.load(f)
      if isinstance(data, list):
        for item in data:
          if not isinstance(item, dict):
            continue
          raw_id = item.get("id") or item.get("categoryId")
          if not str(raw_id or "").strip().isdigit():
            continue
          cid = int(str(raw_id).strip())
          name = str(
              item.get("name") or item.get("categoryName") or ""
          ).strip()
          if not name:
            continue
          path = str(item.get("path") or item.get("fullPath") or name).strip()
          base_map[cid] = {
              "id": cid,
              "name": name,
              "path": path,
              "norm_name": item.get("norm_name") or normalize_cat_text(name),
              "norm_path": item.get("norm_path") or normalize_cat_text(path),
          }
    except Exception:
      pass
  merged = list(base_map.values())
  try:
    save_hb_categories_pool(merged, cache_path)
  except Exception:
    pass
  return merged


def match_hb_category(
    category_hint: str,
    title_hint: str,
    hb_categories: list[dict] | None = None,
    fallback_id: int = 0,
    min_score: float = 0.0,
) -> tuple[int, str]:
  pool = hb_categories if hb_categories else load_hb_categories()
  if not pool:
    pool = get_embedded_categories()

  for raw_text in (category_hint, title_hint):
    norm = normalize_cat_text(raw_text)
    if not norm:
      continue
    for c in pool:
      if norm == c.get("norm_path") or norm == c.get("norm_name"):
        return int(c["id"]), str(c.get("path") or c.get("name") or "")

  combined_norm = normalize_cat_text(f"{category_hint or ''} {title_hint or ''}")
  last_seg = normalize_cat_text(
      re.split(r"[>/|-]", category_hint or title_hint or "")[-1]
  )
  tokens = {t for t in re.split(r"\W+", combined_norm) if len(t) > 1}

  best_id = 0
  best_label = ""
  best_score = -1.0

  for c in pool:
    c_path = c.get("norm_path", "")
    c_name = c.get("norm_name", "")
    c_tokens = {t for t in re.split(r"\W+", f"{c_path} {c_name}") if len(t) > 1}

    s_full = (
        SequenceMatcher(None, combined_norm, c_path).ratio()
        if combined_norm
        else 0.0
    )
    s_seg = SequenceMatcher(None, last_seg, c_name).ratio() if last_seg else 0.0
    overlap = (len(tokens & c_tokens) / max(len(tokens), 1)) if tokens else 0.0
    substr_bonus = (
        0.35 if (c_name and len(c_name) > 2 and c_name in combined_norm) else 0.0
    )
    score = max(s_full, s_seg, overlap * 0.9) + substr_bonus

    if score > best_score:
      best_score = score
      best_id = int(c["id"])
      best_label = str(c.get("path") or c.get("name") or "")

  if best_id > 0:
    return best_id, best_label

  if int(fallback_id or 0) > 0:
    fid = int(fallback_id)
    for c in pool:
      if int(c.get("id", 0)) == fid:
        return fid, str(c.get("path") or c.get("name") or f"Kategori #{fid}")
    return fid, f"Kategori #{fid}"

  first = pool[0]
  return int(first["id"]), str(first["name"])


def resolve_hb_category_id(
    category_hint: str,
    title_hint: str,
    hb_categories: list[dict] | None = None,
    fallback_id: int = 0,
    min_score: float = 0.0,
) -> int:
  cid, _ = match_hb_category(
      category_hint=category_hint,
      title_hint=title_hint,
      hb_categories=hb_categories,
      fallback_id=fallback_id,
      min_score=min_score,
  )
  return cid


def normalize_catalog_product_row(
    row: dict,
    cat_hint: str = "",
    hb_categories: list[dict] | None = None,
    default_stock: int = 10,
    default_shipping: float = 40.0,
    default_commission: float = 15.0,
    fallback_cat_id: int = 0,
) -> dict:
  rec = dict(row or {})
  raw_sku = str(
      rec.get("MerchantSKU") or rec.get("merchantSku") or rec.get("SKU") or ""
  ).strip()
  sku = re.sub(r"\s+", "", tr_upper(raw_sku))
  if not sku:
    sku = f"EFE-{''.join(random.choices(string.ascii_uppercase + string.digits, k=10))}"

  barcode = str(rec.get("Barcode") or rec.get("barcode") or "").strip()
  if not is_valid_ean13(barcode):
    barcode = generate_valid_ean13("868")

  raw_brand = str(rec.get("Brand") or rec.get("Marka") or "").strip()
  brand = format_brand_rule_compliant(raw_brand, fallback="Belirtilmemiş")

  raw_title = str(
      rec.get("ProductName") or rec.get("UrunAdi") or rec.get("Title") or sku
  ).strip()
  title = format_product_title_rule_compliant(
      raw_title, brand=brand, fallback_sku=sku
  )

  color = (
      str(rec.get("Color") or rec.get("Renk") or "Standart").strip()
      or "Standart"
  )
  warranty = (
      str(rec.get("WarrantyPeriod") or rec.get("GarantiSuresi") or "24 Ay").strip()
      or "24 Ay"
  )
  material = (
      str(
          rec.get("Material") or rec.get("Materyal") or "Standart Malzeme"
      ).strip()
      or "Standart Malzeme"
  )
  dimensions = (
      str(
          rec.get("Dimensions") or rec.get("Olcu") or "Belirtilmemiş"
      ).strip()
      or "Belirtilmemiş"
  )

  raw_desc = str(
      rec.get("Description") or rec.get("UrunAciklamasi") or ""
  ).strip()
  desc = format_product_description_rule_compliant(
      raw_desc,
      title=title,
      brand=brand,
      warranty_period=warranty,
      color=color,
      material=material,
      dimensions=dimensions,
  )

  try:
    buy_price = float(rec.get("BuyPrice") or 0.0)
  except Exception:
    buy_price = 0.0
  try:
    price = float(rec.get("Price") or rec.get("price") or 0.0)
  except Exception:
    price = 0.0
  if price <= 0 and buy_price > 0:
    price = round((buy_price * 2.0) + float(default_shipping), 2)
  elif price <= 0:
    price = 199.90
  price = round(price, 2)

  try:
    stock = int(
        float(
            rec.get("Stock")
            if rec.get("Stock") is not None
            else (
                rec.get("stock") if rec.get("stock") is not None else default_stock
            )
        )
    )
  except Exception:
    stock = int(default_stock)
  stock = max(0, stock)

  try:
    vat_rate = int(float(rec.get("VatRate") or rec.get("tax_vat_rate") or 20))
  except Exception:
    vat_rate = 20

  est_profit = rec.get("EstimatedProfit")
  try:
    est_profit_val = (
        round(float(est_profit), 2)
        if est_profit is not None and str(est_profit).strip() != ""
        else round(
            price
            - buy_price
            - float(default_shipping)
            - (price * (float(default_commission) / 100.0)),
            2,
        )
    )
  except Exception:
    est_profit_val = 0.0

  raw_cid = (
      str(rec.get("HBCategoryId") or rec.get("categoryId") or "")
      .replace(".0", "")
      .strip()
  )
  if raw_cid.isdigit() and int(raw_cid) > 0:
    cid = int(raw_cid)
    cname = str(rec.get("HBCategoryName") or "").strip()
    if not cname:
      _, cname = match_hb_category(
          category_hint=cat_hint,
          title_hint=title,
          hb_categories=hb_categories,
          fallback_id=cid,
      )
  else:
    cid, cname = match_hb_category(
        category_hint=cat_hint,
        title_hint=title,
        hb_categories=hb_categories,
        fallback_id=fallback_cat_id,
    )

  img1 = str(rec.get("Image1") or rec.get("Image") or "").strip()
  if not img1 or not img1.lower().startswith(("http://", "https://")):
    img1 = "https://productimages.hepsiburada.net/s/27/552/10194862145586.jpg"

  rec.update({
      "MerchantSKU": sku,
      "Barcode": barcode,
      "HBCategoryId": cid,
      "HBCategoryName": cname,
      "ProductName": title,
      "Brand": brand,
      "Color": color,
      "Material": material,
      "Dimensions": dimensions,
      "WarrantyPeriod": warranty,
      "BuyPrice": round(buy_price, 2),
      "Price": price,
      "EstimatedProfit": est_profit_val,
      "Stock": stock,
      "VatRate": vat_rate,
      "Image1": img1,
      "Description": desc,
  })
  return rec


class GitHubSyncClient:
  """GitHub API (Contents API) veya yerel Git CLI ile dosya ve kod yedekleme."""

  def __init__(self, repo: str, branch: str, token: str, log_cb=None):
    self.repo = (repo or "").strip().strip("/")
    self.branch = (branch or "main").strip()
    self.token = (token or "").strip()
    self.log_cb = log_cb or (lambda msg: None)

  def _gh_request(self, method: str, url: str, payload: dict | None = None):
    headers = {
        "Authorization": f"Bearer {self.token}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "AmazonHB-OtonomBot",
    }
    data = None
    if payload is not None:
      headers["Content-Type"] = "application/json"
      data = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request(url=url, data=data, headers=headers, method=method)
    try:
      with urllib.request.urlopen(req, timeout=30) as resp:
        return resp.getcode() or 200, resp.read().decode(
            "utf-8", errors="replace"
        )
    except urllib.error.HTTPError as err:
      err_txt = (
          err.read().decode("utf-8", errors="replace") if err.fp else str(err)
      )
      return err.code or 500, err_txt
    except Exception as exc:
      return 0, str(exc)

  def push_files_via_api(self, file_paths: list[str], commit_message: str) -> None:
    if not self.repo or "/" not in self.repo or not self.token:
      self.log_cb(
          "⚠️ GitHub Repo (kullanici/repo) ve Personal Access Token gerekli."
      )
      return

    for rel_path in file_paths:
      clean_rel = rel_path.strip()
      if not clean_rel or not os.path.exists(clean_rel):
        self.log_cb(f"ℹ️ Atlandı (dosya bulunamadı): {clean_rel}")
        continue
      if os.path.basename(clean_rel) == SETTINGS_FILE:
        self.log_cb(
            f"🔒 Güvenlik nedeniyle şifre içeren '{SETTINGS_FILE}' GitHub'a"
            " yüklenmedi."
        )
        continue

      with open(clean_rel, "rb") as f:
        b64_content = base64.b64encode(f.read()).decode("ascii")

      repo_file = os.path.basename(clean_rel)
      api_url = f"https://api.github.com/repos/{self.repo}/contents/{urllib.parse.quote(repo_file)}"
      get_status, get_text = self._gh_request(
          "GET", f"{api_url}?ref={urllib.parse.quote(self.branch)}"
      )
      existing_sha = None
      if get_status == 200:
        try:
          existing_sha = json.loads(get_text).get("sha")
        except Exception:
          existing_sha = None

      body: dict = {
          "message": commit_message or f"Bot yedekleme: {repo_file}",
          "content": b64_content,
          "branch": self.branch,
      }
      if existing_sha:
        body["sha"] = existing_sha

      put_status, put_text = self._gh_request("PUT", api_url, payload=body)
      if put_status in (200, 201):
        self.log_cb(
            f"✔ [GitHub API] Yüklendi: {self.repo}/{repo_file}"
            f" (branch={self.branch})"
        )
      else:
        self.log_cb(
            f"⚠️ [GitHub API] {repo_file} HTTP {put_status}: {put_text[:300]}"
        )

  def run_git_cli_push(self, commit_message: str) -> None:
    msg = (
        commit_message.strip()
        or f"Bot otomatik yedek ({datetime.now().strftime('%Y-%m-%d %H:%M')})"
    )
    commands = [
        ["git", "status", "-s"],
        [
            "git",
            "add",
            "bot.py",
            "hb_categories.json",
            "hb_category_attributes.json",
            "integrator.json",
            "hepsiburada_katalog.xlsx",
            "hepsiburada_katalog.xml",
        ],
        ["git", "commit", "-m", msg],
        ["git", "push", "-u", "origin", self.branch],
    ]
    for cmd in commands:
      try:
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        out = (res.stdout or res.stderr or "").strip()
        self.log_cb(
            f"$ {' '.join(cmd)} -> kod={res.returncode} | {out[:300]}"
        )
      except Exception as exc:
        self.log_cb(
            f"❌ Git komutu çalıştırılamadı ({' '.join(cmd)}): {exc}"
        )
        break


class HepsiburadaMPOPClient:
  """Hepsiburada MPOP Canlı/SIT API istemcisi (gzip açma, kategori havuzu, özellik ve multipart import destekli)."""

  def __init__(
      self,
      merchant_id: str,
      username: str,
      password: str,
      user_agent: str = "meridianretail_dev",
      environment: str = "LIVE",
      log_cb=None,
  ):
    self.merchant_id = (merchant_id or "").strip()
    self.username = (username or "").strip()
    self.password = (password or "").strip()
    self.user_agent = (user_agent or "meridianretail_dev").strip()
    self.environment = (environment or "LIVE").strip().upper()
    self.log_cb = log_cb or (lambda msg: None)

  @property
  def base_url(self) -> str:
    return (
        "https://mpop-sit.hepsiburada.com"
        if self.environment == "SIT"
        else "https://mpop.hepsiburada.com"
    )

  def _headers(self, accept: str = "application/json") -> dict[str, str]:
    token = base64.b64encode(
        f"{self.username}:{self.password}".encode("utf-8")
    ).decode("ascii")
    return {
        "Authorization": f"Basic {token}",
        "User-Agent": self.user_agent,
        "Accept": accept,
        "Accept-Encoding": "gzip, deflate",
    }

  def _decode_bytes(self, raw: bytes, headers: dict[str, str]) -> str:
    if not raw:
      return ""
    if headers.get("content-encoding") == "gzip" or raw.startswith(b"\x1f\x8b"):
      try:
        raw = gzip.decompress(raw)
      except Exception:
        pass
    return raw.decode("utf-8", errors="replace")

  def _request(
      self,
      method: str,
      url: str,
      headers: dict[str, str],
      body: bytes | None = None,
      timeout: int = 45,
  ):
    req = urllib.request.Request(url=url, data=body, headers=headers, method=method)
    try:
      with urllib.request.urlopen(req, timeout=timeout) as resp:
        resp_headers = {k.lower(): v for k, v in resp.headers.items()}
        text = self._decode_bytes(resp.read(), resp_headers)
        return resp.getcode() or 200, resp_headers, text
    except urllib.error.HTTPError as err:
      err_headers = {
          k.lower(): v for k, v in (err.headers.items() if err.headers else [])
      }
      raw_err = err.read() if err.fp else str(err).encode("utf-8")
      text = (
          self._decode_bytes(raw_err, err_headers)
          if isinstance(raw_err, bytes)
          else str(raw_err)
      )
      return err.code or 500, err_headers, text
    except Exception as exc:
      return 0, {}, str(exc)

  def _extract_records(self, parsed) -> list[dict]:
    if isinstance(parsed, list):
      return [x for x in parsed if isinstance(x, dict)]
    if isinstance(parsed, dict):
      for key in ("data", "categories", "content", "items", "result"):
        val = parsed.get(key)
        if isinstance(val, list):
          return [x for x in val if isinstance(x, dict)]
        if isinstance(val, dict):
          for sk in ("content", "categories", "items", "data"):
            if isinstance(val.get(sk), list):
              return [x for x in val[sk] if isinstance(x, dict)]
    return []

  def fetch_and_cache_categories(
      self, cache_path: str = HB_CATEGORIES_FILE, page_size: int = 1000
  ) -> list[dict]:
    existing_pool = load_hb_categories(cache_path)
    pool_map: dict[int, dict] = {
        int(c["id"]): dict(c) for c in existing_pool if "id" in c
    }
    fetched_new: list[dict] = []

    candidate_paths = [
        f"{self.base_url}/product/api/categories/get-all-categories",
        f"{self.base_url}/product/api/categories",
    ]

    any_200 = False
    for base_ep in candidate_paths:
      endpoint_worked = False
      for page in range(200):
        params = urllib.parse.urlencode({
            "leaf": "true",
            "status": "ACTIVE",
            "available": "true",
            "version": "1",
            "page": str(page),
            "size": str(page_size),
        })
        url = (
            f"{base_ep}?{params}"
            if page == 0 or "get-all-categories" in base_ep
            else f"{base_ep}?page={page}&size={page_size}"
        )
        self.log_cb(f"🌐 GET {url}")
        status, resp_headers, text = self._request("GET", url, self._headers())
        corr_id = resp_headers.get("x-correlation-id", "-")
        if status != 200:
          self.log_cb(
              f"⚠️ HB Kategori sayfa={page} HTTP {status} (corr={corr_id}):"
              f" {text[:350]}"
          )
          break

        any_200 = True
        endpoint_worked = True
        try:
          parsed = json.loads(text)
        except Exception as exc:
          self.log_cb(f"⚠️ JSON parse hatası (sayfa={page}): {exc}")
          break

        batch = self._extract_records(parsed)
        if not batch:
          break

        added = 0
        for item in batch:
          raw_id = item.get("id") or item.get("categoryId")
          if not str(raw_id or "").strip().isdigit():
            continue
          cid = int(str(raw_id).strip())
          name = str(
              item.get("name")
              or item.get("categoryName")
              or item.get("title")
              or ""
          ).strip()
          if not name:
            continue
          path = str(
              item.get("path")
              or item.get("fullPath")
              or item.get("categoryPath")
              or name
          ).strip()
          rec = {
              "id": cid,
              "name": name,
              "path": path,
              "norm_name": normalize_cat_text(name),
              "norm_path": normalize_cat_text(path),
          }
          pool_map[cid] = rec
          fetched_new.append(rec)
          added += 1

        self.log_cb(
            f"🌳 HB Kategori sayfa={page}: {added} kayıt işlendi (Havuz:"
            f" {len(pool_map)})."
        )
        if len(batch) < page_size or added == 0:
          break

      if endpoint_worked and fetched_new:
        break

    saved_path = save_hb_categories_pool(list(pool_map.values()), cache_path)
    if not any_200:
      self.log_cb(
          "ℹ️ API kategori uç noktası erişim vermedi; gömülü + mevcut şablon"
          f" havuzu aktif ({len(pool_map)} kategori): {saved_path}."
      )
    else:
      self.log_cb(
          f"💾 Kategori havuzu güncellendi ({len(pool_map)} kategori):"
          f" {saved_path}"
      )
    return list(pool_map.values())

  def fetch_category_attributes(
      self,
      category_id: int,
      modified_at_since: str = "",
      save_path: str = HB_ATTRIBUTES_FILE,
  ) -> dict:
    params = {"version": "2"}
    if modified_at_since.strip():
      params["modifiedAtSince"] = modified_at_since.strip()
    query = urllib.parse.urlencode(params)
    url = f"{self.base_url}/product/api/categories/{int(category_id)}/attributes?{query}"
    status, resp_headers, text = self._request("GET", url, self._headers())
    corr_id = resp_headers.get("x-correlation-id", "-")
    self.log_cb(f"📋 GET {url} -> HTTP {status} (corr={corr_id})")
    if status != 200:
      self.log_cb(f"⚠️ Özellik çekme hatası: {text[:400]}")
      return {}
    try:
      parsed = json.loads(text)
    except Exception:
      self.log_cb("⚠️ Özellik yanıtı JSON parse edilemedi.")
      return {}
    result = parsed if isinstance(parsed, dict) else {"data": parsed}
    try:
      cache_map = {}
      if os.path.exists(save_path):
        with open(save_path, "r", encoding="utf-8") as f:
          loaded = json.load(f)
        if isinstance(loaded, dict):
          cache_map = loaded
      cache_map[str(int(category_id))] = result
      with open(save_path, "w", encoding="utf-8") as f:
        json.dump(cache_map, f, ensure_ascii=False, indent=2)
    except Exception:
      pass
    return result

  def fetch_attribute_values(
      self,
      category_id: int,
      attribute_id: str,
      page: int = 0,
      size: int = 1000,
      modified_at_since: str = "",
  ) -> str:
    encoded_attr = urllib.parse.quote(str(attribute_id).strip())
    params = {
        "version": "5",
        "page": str(page),
        "size": str(min(max(1, int(size)), 1000)),
    }
    if modified_at_since.strip():
      params["modifiedAtSince"] = modified_at_since.strip()
    query = urllib.parse.urlencode(params)
    url = f"{self.base_url}/product/api/categories/{int(category_id)}/attribute/{encoded_attr}/values?{query}"
    status, resp_headers, text = self._request("GET", url, self._headers())
    corr_id = resp_headers.get("x-correlation-id", "-")
    self.log_cb(
        f"🏷️ GET {url} -> HTTP {status} (corr={corr_id}) | {text[:600]}"
    )
    return text

  def import_products_multipart(
      self, payload_items: list[dict], file_path: str = DEFAULT_INTEGRATOR_FILE
  ) -> tuple[bool, str]:
    abs_path = os.path.abspath(file_path)
    with open(abs_path, "w", encoding="utf-8") as f:
      json.dump(payload_items, f, ensure_ascii=False, indent=2)
    self.log_cb(
        f"📄 integrator.json oluşturuldu: {abs_path} ({len(payload_items)} ürün)"
    )

    url = f"{self.base_url}/product/api/products/import?version=1"
    boundary = f"----HBIntegratorBoundary{uuid.uuid4().hex}"
    filename = os.path.basename(abs_path)
    with open(abs_path, "rb") as f:
      file_bytes = f.read()

    body = b"".join([
        f"--{boundary}\r\n".encode("utf-8"),
        (
            f'Content-Disposition: form-data; name="file";'
            f' filename="{filename}"\r\n'
        ).encode("utf-8"),
        b"Content-Type: application/json\r\n\r\n",
        file_bytes,
        b"\r\n",
        f"--{boundary}--\r\n".encode("utf-8"),
    ])
    headers = self._headers()
    headers["Content-Type"] = f"multipart/form-data; boundary={boundary}"

    status, resp_headers, text = self._request("POST", url, headers, body=body)
    corr_id = resp_headers.get("x-correlation-id", "-")
    if 200 <= status < 300:
      tid = ""
      try:
        obj = json.loads(text)
        tid = str(
            (obj.get("data") or {}).get("trackingId")
            or obj.get("trackingId")
            or ""
        )
      except Exception:
        pass
      self.log_cb(
          f"✔ [MPOP {self.environment}] HTTP {status} (corr={corr_id}) |"
          f" trackingId={tid}: {text}"
      )
      return True, tid

    self.log_cb(
        f"⚠️ [MPOP {self.environment}] HTTP {status} (corr={corr_id}): {text}"
    )
    return False, ""

  def check_status(self, tracking_id: str) -> str:
    url = f"{self.base_url}/product/api/products/status/{urllib.parse.quote(tracking_id.strip())}"
    status, resp_headers, text = self._request("GET", url, self._headers())
    corr_id = resp_headers.get("x-correlation-id", "-")
    self.log_cb(f"📡 GET {url} -> HTTP {status} (corr={corr_id}) | {text}")
    return text

  def fetch_products_by_status(
      self,
      status: str = "WAITING",
      page: int = 0,
      size: int = 100,
      task_status: bool = False,
  ) -> str:
    safe_size = min(max(1, int(size)), 100)
    params = urllib.parse.urlencode({
        "merchantId": self.merchant_id,
        "status": status.strip().upper(),
        "taskStatus": "true" if task_status else "false",
        "page": str(max(0, int(page))),
        "size": str(safe_size),
    })
    url = f"{self.base_url}/product/api/products/status-query?{params}"
    req_status, resp_headers, text = self._request("GET", url, self._headers())
    corr_id = resp_headers.get("x-correlation-id", "-")
    self.log_cb(
        f"📌 GET {url} -> HTTP {req_status} (corr={corr_id}) | {text[:500]}"
    )
    return text

  def fast_listing(self, items: list[dict]) -> tuple[bool, str]:
    url = f"{self.base_url}/product/api/products/fastlisting"
    headers = self._headers()
    headers["Content-Type"] = "application/json"
    status, resp_headers, text = self._request(
        "POST",
        url,
        headers,
        body=json.dumps(items, ensure_ascii=False).encode("utf-8"),
    )
    corr_id = resp_headers.get("x-correlation-id", "-")
    self.log_cb(f"⚡ fastlisting -> HTTP {status} (corr={corr_id}) | {text}")
    return (200 <= status < 300), text

  def update_inventory(self, items: list[dict]) -> tuple[bool, str]:
    url = f"{self.base_url}/inventory/api/v1/sellers/{urllib.parse.quote(self.merchant_id)}/inventory-uploads"
    headers = self._headers()
    headers["Content-Type"] = "application/json"
    body = json.dumps({"items": items}, ensure_ascii=False).encode("utf-8")
    status, resp_headers, text = self._request("POST", url, headers, body=body)
    corr_id = resp_headers.get("x-correlation-id", "-")
    self.log_cb(
        f"📦 inventory-uploads -> HTTP {status} (corr={corr_id}) | {text}"
    )
    return (200 <= status < 300), text


class SummaryDialog(QDialog):

  def __init__(self, stats, parent=None):
    super().__init__(parent)
    self.setWindowTitle("Tarama ve Finansal Özet Raporu")
    self.setGeometry(300, 300, 460, 360)
    self.setStyleSheet(
        "background-color: #181e2a; color: #e6edf3; font-family: Arial;"
    )

    layout = QVBoxLayout()
    title = QLabel("📊 E-Ticaret Otomasyon Raporu")
    title.setFont(QFont("Arial", 14, QFont.Weight.Bold))
    title.setStyleSheet("color: #4ade80; margin-bottom: 10px;")
    layout.addWidget(title)

    info_text = (
        f"<b>Başarıyla İşlenen Toplam Ürün:</b>"
        f" {stats.get('total_products', 0)}<br>"
        f"<b>Taranan Kategori Sayısı:</b>"
        f" {stats.get('total_categories', 0)}<br>"
        f"<b>Yeniden Denenen (Retry) Kurtarılan:</b>"
        f" {stats.get('recovered_count', 0)}<br>"
        f"<b>Ortalama Alış Fiyatı:</b> {stats.get('avg_buy', 0):.2f} TL<br>"
        f"<b>Ortalama Öngörülen Satış Fiyatı:</b>"
        f" {stats.get('avg_sell', 0):.2f} TL<br>"
        f"<b>Ortalama Tahmini Kâr:</b> {stats.get('avg_profit', 0):.2f} TL<br>"
        f"<b>Kayıt Klasörü:</b> {stats.get('save_path', './')}<br>"
        "<b>Durum:</b> Başarıyla Tamamlandı ve Mağazalara Aktarıldı ✔"
    )
    lbl_info = QLabel(info_text)
    lbl_info.setFont(QFont("Arial", 10))
    lbl_info.setStyleSheet("line-height: 150%; color: #e6edf3;")
    layout.addWidget(lbl_info)

    btn_close = QPushButton("Tamam")
    btn_close.setStyleSheet(
        "background-color: #2e7d32; color: white; font-weight: bold; padding:"
        " 8px; border-radius: 4px;"
    )
    btn_close.clicked.connect(self.accept)
    layout.addWidget(btn_close)
    self.setLayout(layout)


class RepricerThread(QThread):
  log_signal = pyqtSignal(str)
  progress_signal = pyqtSignal(int)
  finished_signal = pyqtSignal(str)

  def __init__(
      self,
      excel_path,
      shipping,
      commission_rate,
      tiers,
      headless_mode,
      accounts_list=None,
      sync_hb=False,
  ):
    super().__init__()
    self.excel_path = excel_path
    self.shipping = shipping
    self.commission_rate = commission_rate
    self.tiers = tiers
    self.headless_mode = headless_mode
    self.accounts_list = accounts_list or []
    self.sync_hb = sync_hb
    self.is_running = True
    self.hb_categories = load_hb_categories()

  def calculate_tiered_price(self, buy_price):
    multiplier = self.tiers["default"]
    for limit, mult in sorted(self.tiers["limits"].items()):
      if buy_price <= limit:
        multiplier = mult
        break
    return (buy_price * multiplier) + self.shipping, multiplier

  async def run_repricer_async(self):
    self.log_signal.emit("🔄 Repricer (Fiyat ve Stok Güncelleyici) başlatıldı...")
    if not os.path.exists(self.excel_path):
      self.log_signal.emit("❌ Hata: Belirtilen Excel katalog dosyası bulunamadı!")
      self.finished_signal.emit("Dosya Bulunamadı")
      return

    try:
      xls = pd.ExcelFile(self.excel_path)
      updated_sheets = {}
      hb_inv_updates = []
      total_rows = 0

      for sheet in xls.sheet_names:
        df = pd.read_excel(xls, sheet)
        if "MerchantSKU" not in df.columns or "BuyPrice" not in df.columns:
          updated_sheets[sheet] = df
          continue
        total_rows += len(df)

      processed_count = 0
      async with async_playwright() as p:
        browser = await p.chromium.launch(
            headless=self.headless_mode,
            args=[
                "--start-maximized",
                "--disable-blink-features=AutomationControlled",
            ],
        )
        context = await browser.new_context(
            viewport={"width": 1280, "height": 800}
        )
        page = await context.new_page()

        for sheet in xls.sheet_names:
          df = pd.read_excel(xls, sheet)
          if "MerchantSKU" not in df.columns or "BuyPrice" not in df.columns:
            continue

          norm_rows = []
          for idx, row in df.iterrows():
            if not self.is_running:
              break
            norm_row = normalize_catalog_product_row(
                row.to_dict(),
                cat_hint=sheet,
                hb_categories=self.hb_categories,
                default_shipping=self.shipping,
                default_commission=self.commission_rate,
            )
            try:
              sku = str(norm_row["MerchantSKU"])
              asin = sku.replace("EFE-", "")
              old_buy = float(norm_row["BuyPrice"])

              pdp_url = f"https://www.amazon.com.tr/dp/{asin}"
              await page.goto(
                  pdp_url, wait_until="domcontentloaded", timeout=10000
              )
              add_btn = page.locator(
                  "input#add-to-cart-button, span#submit.add-to-cart-button"
              )
              is_in_stock = (
                  await add_btn.count() > 0
                  or "Stokta" in await page.locator("body").inner_text()
              )

              if not is_in_stock:
                norm_row["Stock"] = 0
                hb_inv_updates.append({
                    "merchantSku": sku,
                    "availableStock": 0,
                    "price": float(norm_row.get("Price", 0)),
                })
                self.log_signal.emit(
                    f"⚠️ Stok Tükendi: {sku} (Stok: 0 yapıldı)"
                )
              else:
                whole_elem = page.locator(".a-price-whole").first
                if await whole_elem.count() > 0:
                  raw_whole = await whole_elem.inner_text()
                  clean_digits = re.sub(r"[^\d]", "", raw_whole)
                  if clean_digits:
                    new_buy = float(clean_digits)
                    if new_buy != old_buy:
                      new_sell, _ = self.calculate_tiered_price(new_buy)
                      norm_row["BuyPrice"] = new_buy
                      norm_row["Price"] = round(new_sell, 2)
                      hb_inv_updates.append({
                          "merchantSku": sku,
                          "availableStock": int(norm_row.get("Stock", 5)),
                          "price": round(new_sell, 2),
                      })
                      self.log_signal.emit(
                          f"💰 Güncellendi: {sku} | Eski Alış: {old_buy}₺ ->"
                          f" Yeni Alış: {new_buy}₺ | Satış:"
                          f" {round(new_sell, 2)}₺"
                      )
            except Exception:
              pass

            norm_rows.append(
                normalize_catalog_product_row(
                    norm_row,
                    cat_hint=sheet,
                    hb_categories=self.hb_categories,
                    default_shipping=self.shipping,
                    default_commission=self.commission_rate,
                )
            )
            processed_count += 1
            self.progress_signal.emit(
                int((processed_count / max(total_rows, 1)) * 100)
            )

          updated_sheets[sheet] = pd.DataFrame(norm_rows)

        await browser.close()

      with pd.ExcelWriter(self.excel_path, engine="openpyxl") as writer:
        for sheet, df in updated_sheets.items():
          safe_sheet_name = re.sub(r'[\\/*?:"[\]]', "_", str(sheet))[:31]
          df.to_excel(writer, sheet_name=safe_sheet_name, index=False)

      if self.sync_hb and hb_inv_updates and self.accounts_list:
        for acc in self.accounts_list:
          client = HepsiburadaMPOPClient(
              merchant_id=acc.get("merchant_id", ""),
              username=acc.get("username", ""),
              password=acc.get("password", ""),
              user_agent=acc.get("user_agent", "meridianretail_dev"),
              environment=acc.get("environment", "LIVE"),
              log_cb=self.log_signal.emit,
          )
          client.update_inventory(hb_inv_updates)

      self.log_signal.emit(
          "✔ Repricer Tamamlandı! Katalog formatlandı ve güncellendi:"
          f" {self.excel_path}"
      )
      self.finished_signal.emit("Başarıyla Tamamlandı")
    except Exception as e:
      self.log_signal.emit(f"Repricer Hatası: {str(e)}")
      self.finished_signal.emit("Hata Oluştu")

  def run(self):
    asyncio.run(self.run_repricer_async())


class AsyncScraperThread(QThread):
  log_signal = pyqtSignal(str)
  progress_signal = pyqtSignal(int)
  counter_signal = pyqtSignal(int)
  new_category_signal = pyqtSignal(str, str)
  tracking_signal = pyqtSignal(str, str)
  finished_signal = pyqtSignal(dict, dict, str)

  def __init__(
      self,
      min_price,
      max_price,
      shipping,
      commission_rate,
      stock,
      export_xml,
      export_excel,
      save_path,
      categories,
      max_pages,
      custom_banned_words,
      banned_brands,
      tiers,
      prime_only,
      max_delivery_days,
      target_zip,
      headless_mode,
      price_compare,
      accounts_list,
      proxies_list,
      auto_discovery,
      auto_push_hb=True,
      default_hb_category_id=0,
      batch_size=10,
  ):
    super().__init__()
    self.min_price = min_price
    self.max_price = max_price
    self.shipping = shipping
    self.commission_rate = commission_rate
    self.stock = stock
    self.export_xml = export_xml
    self.export_excel = export_excel
    self.save_path = (
        save_path if save_path and save_path != "./" else os.getcwd()
    )
    self.categories = categories
    self.max_pages = max_pages
    self.tiers = tiers
    self.prime_only = prime_only
    self.max_delivery_days = max_delivery_days
    self.target_zip = target_zip
    self.headless_mode = headless_mode
    self.price_compare = price_compare
    self.accounts_list = accounts_list
    self.proxies_list = [
        p.strip() for p in proxies_list.split("\n") if p.strip()
    ]
    self.auto_discovery = auto_discovery
    self.auto_push_hb = auto_push_hb
    self.default_hb_category_id = int(default_hb_category_id or 0)
    self.batch_size = max(1, int(batch_size or 10))
    self.hb_categories = load_hb_categories()

    self.is_paused = False
    self.is_running = True
    self.all_data = {}
    self.global_counter = 0
    self.recovered_count = 0

    self.total_pages_target = len(categories) * max_pages
    self.completed_pages_count = 0

    default_keywords = [
        "cikolata",
        "atistirmalik",
        "biskuvi",
        "gofret",
        "kuruyemis",
        "gida",
        "kozmetik",
        "genel marka",
    ]
    user_words = [
        w.strip().lower()
        for w in custom_banned_words.split(",")
        if w.strip() and w.strip().lower() != "belirtilmemiş"
    ]
    self.food_keywords = list(set(default_keywords + user_words))
    self.banned_brands = [
        b.strip().lower()
        for b in banned_brands.split(",")
        if b.strip() and b.strip().lower() != "belirtilmemiş"
    ]

  def get_random_proxy(self):
    if not self.proxies_list:
      return None
    proxy_item = random.choice(self.proxies_list)
    if "://" not in proxy_item:
      proxy_item = f"http://{proxy_item}"
    return {"server": proxy_item}

  async def extract_real_amazon_brand(self, p_page, raw_title: str) -> str:
    brand_selectors = [
        "a#bylineInfo",
        "#bylineInfo",
        "tr.po-brand td.a-span9 span.a-size-base",
        "tr.po-brand td.a-span9",
        "div[data-csa-c-slot-id='brand-link'] a",
        "[data-attribute-name='brand'] .a-declarative",
        "#productOverview_feature_div tr.a-spacing-small td.a-span9",
    ]
    for sel in brand_selectors:
      try:
        loc = p_page.locator(sel).first
        if await loc.count() > 0:
          txt = (await loc.inner_text()).strip()
          cleaned = clean_extracted_brand_name(txt)
          if cleaned:
            return cleaned
      except Exception:
        continue

    try:
      rows = await p_page.locator("table tr").all()
      for r in rows[:25]:
        r_txt = (await r.inner_text()).strip()
        if re.search(r"\b(marka|brand)\b", r_txt, flags=re.IGNORECASE):
          parts = re.split(r"[\t\n]+", r_txt)
          for part in parts[1:]:
            cleaned = clean_extracted_brand_name(part)
            if cleaned:
              return cleaned
    except Exception:
      pass

    first_tok = (
        raw_title.split()[0] if (raw_title and raw_title.strip()) else ""
    )
    cleaned_first = clean_extracted_brand_name(first_tok)
    if cleaned_first and tr_lower(cleaned_first) not in {
        "urun",
        "ürün",
        "yeni",
        "orijinal",
        "set",
        "paket",
    }:
      return cleaned_first
    return "Belirtilmemiş"

  def extract_attributes(self, title, desc):
    text = f"{title} {desc}".lower()
    colors = [
        "siyah",
        "beyaz",
        "gri",
        "kirmizi",
        "mavi",
        "yesil",
        "sari",
        "pembe",
        "turuncu",
        "kahverengi",
        "gumus",
        "metalik",
        "antrasit",
        "bej",
        "lacivert",
    ]
    found_color = "Standart"
    for c in colors:
      if c in text:
        found_color = c.capitalize()
        break

    warranty = "24 Ay"
    if "1 yıl" in text or "12 ay" in text:
      warranty = "12 Ay"
    elif "3 yıl" in text or "36 ay" in text:
      warranty = "36 Ay"
    return found_color, warranty

  def _enrich_and_match_items(
      self, cat_name: str, items: list[dict]
  ) -> list[dict]:
    return [
        normalize_catalog_product_row(
            it,
            cat_hint=cat_name,
            hb_categories=self.hb_categories,
            default_stock=self.stock,
            default_shipping=self.shipping,
            default_commission=self.commission_rate,
            fallback_cat_id=self.default_hb_category_id,
        )
        for it in (items or [])
    ]

  def save_data_to_disk(self, data_to_save):
    if not data_to_save:
      return

    prepared_to_save = {
        cname: self._enrich_and_match_items(cname, items)
        for cname, items in data_to_save.items()
        if items
    }
    if not prepared_to_save:
      return

    excel_file = os.path.join(self.save_path, "hepsiburada_katalog.xlsx")
    existing_data = {}

    if os.path.exists(excel_file):
      try:
        xls = pd.ExcelFile(excel_file)
        for sheet in xls.sheet_names:
          df_old = pd.read_excel(xls, sheet)
          existing_data[sheet] = self._enrich_and_match_items(
              sheet, df_old.to_dict("records")
          )
      except Exception:
        pass

    merged_data = {}
    all_categories = set(
        list(existing_data.keys()) + list(prepared_to_save.keys())
    )

    for cat in all_categories:
      old_items = {
          str(item.get("MerchantSKU", "")): item
          for item in existing_data.get(cat, [])
          if item.get("MerchantSKU")
      }
      new_items = prepared_to_save.get(cat, [])
      for item in new_items:
        sku = str(item.get("MerchantSKU", ""))
        if sku:
          old_items[sku] = item
      merged_data[cat] = list(old_items.values())

    try:
      with pd.ExcelWriter(excel_file, engine="openpyxl") as writer:
        for cname, items in merged_data.items():
          if items:
            safe_cname = re.sub(r'[\\/*?:"[\]]', "_", str(cname))[:31]
            pd.DataFrame(items).to_excel(
                writer, sheet_name=safe_cname, index=False
            )
      self.log_signal.emit(
          f"✔ [Kayıt & Otomatik Eşleştirme] Excel Güncellendi: {excel_file}"
      )
    except Exception as e:
      self.log_signal.emit(f"Excel Kayıt Hatası: {str(e)}")

    if self.export_xml:
      try:
        root = ET.Element("Products")
        for cname, items in merged_data.items():
          for item in items:
            prod = ET.SubElement(root, "Product")
            ET.SubElement(prod, "Category").text = cname
            for k, v in item.items():
              ET.SubElement(prod, k).text = str(v)

        xml_str = minidom.parseString(
            ET.tostring(root, "utf-8")
        ).toprettyxml(indent="  ")
        xml_file = os.path.join(self.save_path, "hepsiburada_katalog.xml")
        with open(xml_file, "w", encoding="utf-8") as f:
          f.write(xml_str)
        self.log_signal.emit(
            f"✔ [Kayıt & Otomatik Eşleştirme] XML Güncellendi: {xml_file}"
        )
      except Exception as e:
        self.log_signal.emit(f"XML Kayıt Hatası: {str(e)}")

  def build_hb_payload_for_store(self, merchant_id: str) -> list[dict]:
    payload = []
    for cat_name, items in self.all_data.items():
      for it in items:
        norm_it = normalize_catalog_product_row(
            it,
            cat_hint=cat_name,
            hb_categories=self.hb_categories,
            default_stock=self.stock,
            default_shipping=self.shipping,
            default_commission=self.commission_rate,
            fallback_cat_id=self.default_hb_category_id,
        )
        hb_cat_id = int(norm_it.get("HBCategoryId") or 0)
        if hb_cat_id <= 0:
          hb_cat_id, _ = match_hb_category(
              category_hint=cat_name,
              title_hint=str(norm_it.get("ProductName", "")),
              hb_categories=self.hb_categories,
              fallback_id=self.default_hb_category_id,
          )

        warranty_num = 24
        w_match = re.search(
            r"(\d+)", str(norm_it.get("WarrantyPeriod", "24"))
        )
        if w_match:
          warranty_num = int(w_match.group(1))

        barcode = str(norm_it.get("Barcode", "")).strip()
        if not is_valid_ean13(barcode):
          barcode = generate_valid_ean13("868")

        sku = re.sub(
            r"\s+", "", tr_upper(str(norm_it.get("MerchantSKU", "")).strip())
        )
        brand = format_brand_rule_compliant(
            str(norm_it.get("Brand", "Belirtilmemiş")),
            fallback="Belirtilmemiş",
        )
        title = format_product_title_rule_compliant(
            str(norm_it.get("ProductName", "")),
            brand=brand,
            fallback_sku=sku,
        )
        desc = format_product_description_rule_compliant(
            str(norm_it.get("Description", title)), title=title, brand=brand
        )
        img = (
            str(norm_it.get("Image1", "")).strip()
            or "https://productimages.hepsiburada.net/s/27/552/10194862145586.jpg"
        )

        payload.append({
            "categoryId": hb_cat_id,
            "merchant": merchant_id,
            "attributes": {
                "merchantSku": sku,
                "VaryantGroupID": f"VG-{sku}",
                "Barcode": barcode,
                "UrunAdi": title,
                "UrunAciklamasi": desc,
                "Marka": brand,
                "GarantiSuresi": warranty_num,
                "kg": 1.0,
                "tax_vat_rate": int(norm_it.get("VatRate", 20)),
                "price": round(float(norm_it.get("Price", 0)), 2),
                "stock": int(norm_it.get("Stock", self.stock)),
                "Image1": img,
            },
        })
    return payload

  def send_to_multiple_accounts(self):
    if not self.auto_push_hb:
      self.log_signal.emit(
          "ℹ️ Canlı HB API aktarımı pasif; yalnızca Excel/XML çıktıları üretildi."
      )
      return
    if not self.accounts_list:
      self.log_signal.emit(
          "⚠️ Tanımlı Hepsiburada mağazası yok; 'Çoklu Mağaza API'"
          " sekmesinden mağaza ekleyin."
      )
      return
    if not self.all_data:
      self.log_signal.emit("ℹ️ Aktarılacak taranmış ürün bulunamadı.")
      return

    self.log_signal.emit(
        "🚀 Otomatik eşleşmiş tüm ürünlerin Hepsiburada mağazalarına MPOP"
        " multipart gönderimi başlatılıyor..."
    )
    for acc in self.accounts_list:
      name = acc.get("name", "Mağaza")
      mid = acc.get("merchant_id", "")
      usr = acc.get("username", "")
      pwd = acc.get("password", "")
      ua = acc.get("user_agent", "meridianretail_dev")
      env = acc.get("environment", "LIVE")

      if not mid or not usr or not pwd:
        self.log_signal.emit(
            f"⚠️ '{name}' mağazasında eksik API bilgisi var, atlandı."
        )
        continue

      payload = self.build_hb_payload_for_store(mid)
      if not payload:
        self.log_signal.emit(f"❌ [{name}] Gönderilebilir ürün bulunamadı.")
        continue

      client = HepsiburadaMPOPClient(
          merchant_id=mid,
          username=usr,
          password=pwd,
          user_agent=ua,
          environment=env,
          log_cb=self.log_signal.emit,
      )

      safe_name = re.sub(r"[^A-Za-z0-9_-]+", "_", name)
      batches = [
          payload[i : i + self.batch_size]
          for i in range(0, len(payload), self.batch_size)
      ]
      self.log_signal.emit(
          f"-> Mağaza Aktarılıyor: {name} [{env}] ({len(payload)} ürün,"
          f" {len(batches)} paket)"
      )

      for b_idx, batch in enumerate(batches, start=1):
        if not self.is_running:
          break
        part_file = f"integrator_{safe_name}_b{b_idx}.json"
        ok, tid = client.import_products_multipart(batch, file_path=part_file)
        if ok and tid:
          self.tracking_signal.emit(tid, f"{name} (Paket #{b_idx})")
        time.sleep(0.3)

  def is_filtered(self, title, desc):
    text = f"{title} {desc}".lower()
    for kw in self.food_keywords:
      if kw and re.search(r"\b" + re.escape(kw) + r"\b", text):
        return True, f"Yasakli Kelime ({kw})"
    for brand in self.banned_brands:
      if brand and re.search(r"\b" + re.escape(brand) + r"\b", text):
        return True, f"Yasakli Marka ({brand})"
    return False, ""

  async def parse_amazon_price(self, page):
    try:
      selectors = [
          ".a-price-whole",
          "span.a-price span.a-offscreen",
          "#priceblock_ourprice",
          "#priceblock_dealprice",
          ".a-price.a-text-price span.a-offscreen",
      ]
      for sel in selectors:
        elem = page.locator(sel).first
        if await elem.count() > 0:
          raw_text = await elem.inner_text()
          clean_digits = re.sub(r"[^\d]", "", raw_text)
          if clean_digits:
            val = float(clean_digits)
            if val > 999999:
              val = val / 100
            return val
      return 0.0
    except Exception:
      return 0.0

  async def check_delivery_and_prime(self, page):
    try:
      page_text = (await page.locator("body").inner_text()).lower()
    except Exception:
      page_text = ""

    is_prime = False
    if self.prime_only:
      if (
          "prime" in page_text
          or await page.locator("i.a-icon-prime").count() > 0
      ):
        is_prime = True
      else:
        return False, False

    if self.max_delivery_days > 0:
      delivery_days = 1 if ("yarın" in page_text or "bugün" in page_text) else 99
      match = re.search(r"(\d+)\s*gün", page_text)
      if match:
        delivery_days = int(match.group(1))
      if delivery_days > self.max_delivery_days:
        return False, is_prime

    return True, is_prime

  def calculate_tiered_price(self, buy_price):
    multiplier = self.tiers["default"]
    for limit, mult in sorted(self.tiers["limits"].items()):
      if buy_price <= limit:
        multiplier = mult
        break
    return (buy_price * multiplier) + self.shipping, multiplier

  async def scrape_category_async(
      self, cat_name, base_url, semaphore, is_retry=False
  ):
    async with semaphore:
      if not self.is_running:
        return cat_name, [], [], False

      cat_items = []
      seen_asins = set()
      discovered_links = []
      failed_category = False
      proxy_conf = self.get_random_proxy()

      async with async_playwright() as p:
        try:
          browser = await p.chromium.launch(
              headless=self.headless_mode,
              proxy=proxy_conf,
              args=[
                  "--start-maximized",
                  "--disable-blink-features=AutomationControlled",
              ],
          )
          context = await browser.new_context(
              viewport={"width": 1280, "height": 800}
          )
          if self.target_zip:
            try:
              await context.add_cookies([{
                  "name": "postal-code",
                  "value": self.target_zip,
                  "domain": ".amazon.com.tr",
                  "path": "/",
              }])
            except Exception:
              pass
          page = await context.new_page()

          try:
            await page.goto(
                "https://www.amazon.com.tr",
                wait_until="domcontentloaded",
                timeout=25000,
            )
            cookie_btn = page.locator("input#sp-cc-accept, button#sp-cc-accept")
            if await cookie_btn.count() > 0:
              await cookie_btn.first.click()
          except Exception:
            pass

          for page_num in range(1, self.max_pages + 1):
            if not self.is_running:
              break
            target_url = (
                base_url
                if "bestsellers" in base_url
                else f"{base_url}&page={page_num}"
                if "?" in base_url
                else f"{base_url}?page={page_num}"
            )
            prefix_label = "[RETRY] " if is_retry else ""
            self.log_signal.emit(
                f"{prefix_label}[{cat_name}] Sayfa {page_num} taranıyor..."
            )

            try:
              await page.goto(
                  target_url, wait_until="domcontentloaded", timeout=25000
              )
            except Exception:
              failed_category = True
              continue

            self.completed_pages_count += 1
            pct = int(
                (self.completed_pages_count / max(self.total_pages_target, 1))
                * 100
            )
            self.progress_signal.emit(min(pct, 100))

            if self.auto_discovery and page_num == 1 and not is_retry:
              try:
                discovery_selectors = [
                    "div[data-csa-c-type='element'] a",
                    "div.a-section.apb-browse-refinements a",
                    "#s-refinements a",
                    "div.s-refinement-identifier a",
                    "div[id*='refinements'] a",
                ]
                for sel in discovery_selectors:
                  rel = page.locator(sel)
                  count = await rel.count()
                  if count > 0:
                    for i in range(min(count, 10)):
                      try:
                        href = await rel.nth(i).get_attribute("href")
                        txt = await rel.nth(i).inner_text()
                        if href and ("/s?" in href or "/b?" in href) and txt:
                          full_url = (
                              f"https://www.amazon.com.tr{href}"
                              if href.startswith("/")
                              else href
                          )
                          clean_txt = txt.strip().replace("\n", " ")[:35]
                          if clean_txt and not any(
                              k in clean_txt.lower()
                              for k in [
                                  "kasim",
                                  "kargo",
                                  "teslimat",
                                  "prime",
                                  "stars",
                                  "fiyat",
                                  "değerlendirme",
                              ]
                          ):
                            if (clean_txt, full_url) not in discovered_links:
                              discovered_links.append((clean_txt, full_url))
                      except Exception:
                        continue
                    if discovered_links:
                      break
              except Exception:
                pass

            try:
              products = await page.locator(
                  "div.s-result-item[data-asin]:not([data-asin=''])"
              ).all()
              asins = [
                  await prod.get_attribute("data-asin") for prod in products
              ]
              asins = [
                  a
                  for a in asins
                  if a and len(a) == 10 and a not in seen_asins
              ]
              seen_asins.update(asins)
            except Exception:
              asins = []

            if not asins:
              continue

            for asin in asins:
              if not self.is_running:
                break
              p_page = None
              try:
                p_page = await context.new_page()
                await p_page.goto(
                    f"https://www.amazon.com.tr/dp/{asin}",
                    wait_until="domcontentloaded",
                    timeout=10000,
                )

                valid_del, _ = await self.check_delivery_and_prime(p_page)
                if not valid_del:
                  await p_page.close()
                  continue

                title_elem = p_page.locator("#productTitle, h1 span, #title")
                if await title_elem.count() > 0:
                  raw_title = (await title_elem.first.inner_text()).strip()
                else:
                  raw_title = f"Urun ({asin})"

                desc_elem = p_page.locator(
                    "#feature-bullets, #productDescription, div.a-section.feature"
                )
                if await desc_elem.count() > 0:
                  raw_desc = (await desc_elem.first.inner_text()).strip()
                else:
                  raw_desc = raw_title

                if self.is_filtered(raw_title, raw_desc)[0]:
                  await p_page.close()
                  continue

                buy_price = await self.parse_amazon_price(p_page)
                if (
                    buy_price <= 0
                    or buy_price < self.min_price
                    or buy_price > self.max_price
                ):
                  await p_page.close()
                  continue

                sell_price, _ = self.calculate_tiered_price(buy_price)
                profit = (
                    sell_price
                    - buy_price
                    - self.shipping
                    - (sell_price * (self.commission_rate / 100.0))
                )

                img_elem = p_page.locator(
                    "#landingImage, #imgBlkFront, img.a-dynamic-image"
                )
                img = (
                    await img_elem.first.get_attribute("src")
                    if await img_elem.count() > 0
                    else ""
                )

                color, warranty = self.extract_attributes(raw_title, raw_desc)
                extracted_brand = await self.extract_real_amazon_brand(
                    p_page, raw_title
                )
                clean_brand = format_brand_rule_compliant(
                    extracted_brand, fallback="Belirtilmemiş"
                )
                clean_title = format_product_title_rule_compliant(
                    raw_title, brand=clean_brand, fallback_sku=f"EFE-{asin}"
                )
                clean_desc = format_product_description_rule_compliant(
                    raw_desc,
                    title=clean_title,
                    brand=clean_brand,
                    warranty_period=warranty,
                    color=color,
                )
                hb_cid, hb_cname = match_hb_category(
                    category_hint=cat_name,
                    title_hint=clean_title,
                    hb_categories=self.hb_categories,
                    fallback_id=self.default_hb_category_id,
                )
                await p_page.close()

                cat_items.append({
                    "MerchantSKU": f"EFE-{asin}",
                    "Barcode": generate_valid_ean13("868"),
                    "HBCategoryId": hb_cid,
                    "HBCategoryName": hb_cname,
                    "ProductName": clean_title,
                    "Brand": clean_brand,
                    "Color": color,
                    "WarrantyPeriod": warranty,
                    "BuyPrice": buy_price,
                    "Price": round(sell_price, 2),
                    "EstimatedProfit": round(profit, 2),
                    "Stock": self.stock,
                    "VatRate": 20,
                    "Image1": img,
                    "Description": clean_desc,
                })
                self.global_counter += 1
                self.counter_signal.emit(self.global_counter)
              except Exception:
                if p_page:
                  try:
                    await p_page.close()
                  except Exception:
                    pass
                continue
          try:
            await browser.close()
          except Exception:
            pass
        except Exception:
          failed_category = True
      return cat_name, cat_items, discovered_links, failed_category

  async def main_async_runner(self):
    self.log_signal.emit(
        "Ultra Asenkron tarama motoru başlatıldı (Havuzdaki HB kategori sayısı:"
        f" {len(self.hb_categories)})..."
    )
    semaphore = asyncio.Semaphore(3)

    current_categories = dict(self.categories)
    processed_categories = set()
    failed_categories_queue = {}

    total_b, total_s, total_p = 0.0, 0.0, 0.0

    while current_categories:
      if not self.is_running:
        break
      batch = {
          c: u
          for c, u in current_categories.items()
          if c not in processed_categories
      }
      if not batch:
        break

      processed_categories.update(batch.keys())
      results = await asyncio.gather(*(
          self.scrape_category_async(c, u, semaphore, is_retry=False)
          for c, u in batch.items()
      ))

      batch_data_to_save = {}
      for cat_name, items, disc, is_failed in results:
        if is_failed:
          failed_categories_queue[cat_name] = batch[cat_name]
          self.log_signal.emit(
              "⚠️ Kategori Zaman Aşımına Uğradı / Es Geçildi (Retry Kuyruğuna"
              f" Eklendi): {cat_name}"
          )

        if items:
          enriched = self._enrich_and_match_items(cat_name, items)
          self.all_data.setdefault(cat_name, []).extend(enriched)
          batch_data_to_save[cat_name] = enriched
          for it in enriched:
            total_b += it["BuyPrice"]
            total_s += it["Price"]
            total_p += it["EstimatedProfit"]

        if self.auto_discovery and disc:
          for d_n, d_u in disc:
            new_key = f"Keşif: {d_n}"
            if (
                new_key not in current_categories
                and new_key not in processed_categories
            ):
              current_categories[new_key] = d_u
              self.total_pages_target += self.max_pages
              self.new_category_signal.emit(new_key, d_u)
              self.log_signal.emit(
                  f"✨ Yeni Kategori Keşfedildi ve Kuyruğa Eklendi: {new_key}"
              )

      if batch_data_to_save:
        self.save_data_to_disk(batch_data_to_save)

    if failed_categories_queue and self.is_running:
      self.log_signal.emit(
          "🔄 Es Geçilen/Başarısız Olunan"
          f" {len(failed_categories_queue)} Kategori İçin Geri Dönüş (Retry"
          " Pass) Başlatılıyor..."
      )
      await asyncio.sleep(3)

      retry_results = await asyncio.gather(*(
          self.scrape_category_async(c, u, semaphore, is_retry=True)
          for c, u in failed_categories_queue.items()
      ))
      retry_data_to_save = {}

      for cat_name, items, disc, is_still_failed in retry_results:
        if items:
          enriched = self._enrich_and_match_items(cat_name, items)
          self.recovered_count += len(enriched)
          self.all_data.setdefault(cat_name, []).extend(enriched)
          retry_data_to_save[cat_name] = enriched
          for it in enriched:
            total_b += it["BuyPrice"]
            total_s += it["Price"]
            total_p += it["EstimatedProfit"]
          self.log_signal.emit(
              f"✔ Kurtarılan Kategori: {cat_name} ({len(enriched)} ürün eklendi)"
          )
        elif is_still_failed:
          self.log_signal.emit(
              f"❌ Kategori Tamamen Erişilemez (Atlandı): {cat_name}"
          )

      if retry_data_to_save:
        self.save_data_to_disk(retry_data_to_save)

    self.send_to_multiple_accounts()

    stats = {
        "total_products": self.global_counter,
        "total_categories": len(self.all_data),
        "recovered_count": self.recovered_count,
        "avg_buy": total_b / self.global_counter
        if self.global_counter > 0
        else 0,
        "avg_sell": total_s / self.global_counter
        if self.global_counter > 0
        else 0,
        "avg_profit": total_p / self.global_counter
        if self.global_counter > 0
        else 0,
        "save_path": self.save_path,
    }
    self.progress_signal.emit(100)
    self.finished_signal.emit(self.all_data, stats, "Tamamlandi!")

  def run(self):
    asyncio.run(self.main_async_runner())


DARK_STYLESHEET = """
QWidget {
    background-color: #12161f;
    color: #e6edf3;
    font-family: 'Segoe UI', Arial, sans-serif;
    font-size: 13px;
}
QGroupBox {
    background-color: #181e2a;
    border: 1px solid #2b3548;
    border-radius: 6px;
    margin-top: 10px;
    padding-top: 14px;
    font-weight: bold;
    color: #9ecbff;
}
QGroupBox::title {
    subcontrol-origin: margin;
    left: 10px;
    padding: 0 6px;
}
QLineEdit, QSpinBox, QDoubleSpinBox, QComboBox, QTextEdit, QTableWidget {
    background-color: #0e121a;
    color: #f0f6fc;
    border: 1px solid #303c52;
    border-radius: 4px;
    padding: 5px 8px;
    selection-background-color: #2563eb;
    selection-color: #ffffff;
}
QHeaderView::section {
    background-color: #1f293d;
    color: #e6edf3;
    padding: 6px;
    border: 1px solid #303c52;
    font-weight: bold;
}
QComboBox QAbstractItemView {
    background-color: #141a24;
    color: #f0f6fc;
    border: 1px solid #3b4a66;
    selection-background-color: #2563eb;
    selection-color: #ffffff;
}
QCheckBox {
    spacing: 6px;
    color: #e6edf3;
}
QCheckBox::indicator {
    width: 16px;
    height: 16px;
    border-radius: 3px;
    border: 1px solid #485875;
    background-color: #0e121a;
}
QCheckBox::indicator:checked {
    background-color: #2563eb;
    border: 1px solid #3b82f6;
}
QPushButton {
    background-color: #1f293d;
    color: #f0f6fc;
    border: 1px solid #384661;
    border-radius: 5px;
    padding: 7px 14px;
    font-weight: 600;
}
QPushButton:hover {
    background-color: #2a3854;
    border-color: #58a6ff;
}
QScrollArea {
    background-color: #12161f;
    border: none;
}
QScrollArea > QWidget > QWidget {
    background-color: #12161f;
}
QTabWidget::pane {
    border: 1px solid #2b3548;
    background-color: #12161f;
}
QTabBar::tab {
    background-color: #181e2a;
    color: #9ba7b4;
    padding: 8px 16px;
    border: 1px solid #2b3548;
    border-bottom: none;
    border-top-left-radius: 5px;
    border-top-right-radius: 5px;
    margin-right: 2px;
}
QTabBar::tab:selected {
    background-color: #232d40;
    color: #ffffff;
    font-weight: bold;
}
"""


class AmazonScraperApp(QMainWindow):
  api_log_signal = pyqtSignal(str)
  tracking_added_signal = pyqtSignal(str, str)

  def __init__(self):
    super().__init__()
    self.setWindowTitle(
        "Amazon 200k+ & Hepsiburada MPOP Tam Donanımlı Otonom Bot"
    )
    self.setGeometry(80, 60, 1280, 940)

    self.category_links = {
        "Elektronik - Ses ve Görüntü": (
            "https://www.amazon.com.tr/s?k=elektronik"
        ),
        "Bilgisayar ve Tablet": (
            "https://www.amazon.com.tr/s?k=bilgisayar+tablet"
        ),
        "Cep Telefonu ve Aksesuarları": (
            "https://www.amazon.com.tr/s?k=cep+telefonu+aksesuar"
        ),
        "Ev ve Yaşam Ürünleri": "https://www.amazon.com.tr/s?k=ev+ve+yasam",
        "Mutfak Gereçleri ve Ekipmanları": (
            "https://www.amazon.com.tr/s?k=mutfak+gerecleri"
        ),
        "Kahve Makinesi ve Ekipmanları": (
            "https://www.amazon.com.tr/s?k=kahve+makinesi"
        ),
        "Kahve Makineleri Aksesuar ve Yedek Parça": (
            "https://www.amazon.com.tr/s?k=kahve+makineleri+aksesuarlari"
        ),
        "Küçük Ev Aletleri Genel": (
            "https://www.amazon.com.tr/s?k=kucuk+ev+aletleri"
        ),
        "Yapı Market ve Hırdavat": "https://www.amazon.com.tr/s?k=yapi+market",
        "El Aletleri Takım Seti": "https://www.amazon.com.tr/s?k=el+aletleri",
        "Elektrikli El Aletleri": (
            "https://www.amazon.com.tr/s?k=elektrikli+el+aletleri"
        ),
        "Bahçe ve Çim Bakım": "https://www.amazon.com.tr/s?k=bahce+aletleri",
        "Oto Aksesuar ve Bakım": "https://www.amazon.com.tr/s?k=oto+aksesuar",
        "Ev Gereçleri ve Düzenleyiciler": (
            "https://www.amazon.com.tr/s?k=ev+duzenleyici"
        ),
        "Aydınlatma dan Armatür": "https://www.amazon.com.tr/s?k=aydinlatma",
        "Banyo ve Musluk Batarya": (
            "https://www.amazon.com.tr/s?k=banyo+aksesuarlari"
        ),
        "Kamp ve Outdoor Malzemeleri": (
            "https://www.amazon.com.tr/s?k=kamp+malzemeleri"
        ),
        "Akıllı Ev ve Güvenlik Sistemleri": (
            "https://www.amazon.com.tr/s?k=guvenlik+kamerasi"
        ),
        "Ofis ve Kırtasiye Malzemeleri": (
            "https://www.amazon.com.tr/s?k=ofis+malzemeleri"
        ),
        "Spor ve Fitness Aletleri": "https://www.amazon.com.tr/s?k=spor+aletleri",
        "Kişisel Bakım ve Kozmetik": (
            "https://www.amazon.com.tr/s?k=kisisel+bakim+kozmetik"
        ),
        "Oyuncak ve Hobi": "https://www.amazon.com.tr/s?k=oyuncak",
        "Evcil Hayvan Ürünleri": (
            "https://www.amazon.com.tr/s?k=kedi+kopek+mama+kabi"
        ),
        "Robot Süpürge ve Yedek Parça": (
            "https://www.amazon.com.tr/s?k=robot+supurge+aksesuarlari"
        ),
        "Priz ve Anahtar": (
            "https://www.amazon.com.tr/s?k=elektrik+anahtari+priz"
        ),
        "Hobi Ahşap Boyama": (
            "https://www.amazon.com.tr/s?k=hobi+ahsap+boyama+malzemeleri"
        ),
        "Bahçe Mobilyası Kılıfı": (
            "https://www.amazon.com.tr/s?k=bahce+mobilyasi+koruma+kilifi"
        ),
        "Barbekü ve Mangal Malzemeleri": (
            "https://www.amazon.com.tr/s?k=mangal+barbeku+aksesuarlari"
        ),
        "Akülü Matkap Vidalama": (
            "https://www.amazon.com.tr/s?k=akulu+matkap+vidalama"
        ),
        "Matkap Ucu Seti": "https://www.amazon.com.tr/s?k=matkap+ucu+seti",
        "Darbeli Somun Sıkma": (
            "https://www.amazon.com.tr/s?k=darbeli+somun+sikma"
        ),
        "Lazer Metre Terazi": (
            "https://www.amazon.com.tr/s?k=lazer+metre+terazi"
        ),
        "Silikon Tabancası Mastik": (
            "https://www.amazon.com.tr/s?k=silikon+tabancasi+mastik"
        ),
        "Zımpara Makinesi": "https://www.amazon.com.tr/s?k=zimpara+makinesi",
        "Takım Çantası": "https://www.amazon.com.tr/s?k=takim+cantasi",
        "Cıvata Somun Dübel Seti": (
            "https://www.amazon.com.tr/s?k=civata+somun+dubel+seti"
        ),
        "Kaynak Makinesi": "https://www.amazon.com.tr/s?k=kaynak+makinesi",
        "Kompresor Hava Pompasi": (
            "https://www.amazon.com.tr/s?k=kompresor+hava+pompasi"
        ),
        "Teleskopik Merdiven": (
            "https://www.amazon.com.tr/s?k=merdiven+teleskopik"
        ),
        "Bahçe Sulama Hortumu": (
            "https://www.amazon.com.tr/s?k=bahce+sulama+hortumu"
        ),
        "Tırpan Misinası": "https://www.amazon.com.tr/s?k=tirpan+misinasi",
        "Budama Makası": "https://www.amazon.com.tr/s?k=budama+makasi",
        "IP Güvenlik Kamerası": (
            "https://www.amazon.com.tr/s?k=guvenlik+kamerasi+ip"
        ),
        "Akıllı Kapı Kilidi": (
            "https://www.amazon.com.tr/s?k=akilli+kapI+kilidi"
        ),
        "LED Projektör Dış Mekan": (
            "https://www.amazon.com.tr/s?k=led+projektor+dis+mekan"
        ),
        "Oto Paspas Bagaj Havuzu": (
            "https://www.amazon.com.tr/s?k=oto+paspas+bagaj+havuzu"
        ),
        "Oto Bakım Temizlik Ürünleri": (
            "https://www.amazon.com.tr/s?k=oto+bakim+temizlik+urunleri"
        ),
        "Kamp Çadırı Uyku Tulumu": (
            "https://www.amazon.com.tr/s?k=kamp+cadiri+uyku+tulumu"
        ),
        "El Feneri Kafa Lambası": (
            "https://www.amazon.com.tr/s?k=el+feneri+kafa+lambasi"
        ),
    }
    self.cat_checkboxes = {}
    self.accounts_data = []
    self.hb_pool = load_hb_categories()
    self.tracking_history = self.load_tracking_history()
    self.thread = None
    self.repricer_thread = None

    self.api_log_signal.connect(self.append_log)
    self.tracking_added_signal.connect(self.on_tracking_added_from_worker)

    self.scheduler_timer = QTimer(self)
    self.scheduler_timer.timeout.connect(self.check_scheduled_run)
    self.scheduler_timer.start(60000)

    self.initUI()
    self.load_all_settings()
    self.refresh_pool_status_label()

  def refresh_pool_status_label(self):
    if hasattr(self, "lbl_pool_info"):
      self.lbl_pool_info.setText(
          f"HB Kategori Havuzu: {len(self.hb_pool)} aktif kategori"
          f" ({HB_CATEGORIES_FILE}) — Otomatik Birebir/Alternatif Eşleştirme"
          " Açık"
      )

  def append_log(self, msg: str):
    ts = datetime.now().strftime("%H:%M:%S")
    self.log_box.append(f"[{ts}] {msg}")

  def on_tracking_added_from_worker(self, tid: str, note: str):
    self.txt_tracking_id.setText(tid)
    self.record_tracking_id(tid, note)

  def load_tracking_history(self):
    if not os.path.exists(TRACKING_HISTORY_FILE):
      return []
    try:
      with open(TRACKING_HISTORY_FILE, "r", encoding="utf-8") as f:
        data = json.load(f)
      return data if isinstance(data, list) else []
    except Exception:
      return []

  def record_tracking_id(self, tid: str, note: str = ""):
    tid = (tid or "").strip()
    if not tid:
      return
    self.tracking_history = [
        x for x in self.tracking_history if x.get("trackingId") != tid
    ]
    self.tracking_history.insert(0, {
        "trackingId": tid,
        "note": note,
        "time": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    })
    self.tracking_history = self.tracking_history[:50]
    try:
      with open(TRACKING_HISTORY_FILE, "w", encoding="utf-8") as f:
        json.dump(self.tracking_history, f, ensure_ascii=False, indent=2)
    except Exception:
      pass
    self.refresh_tracking_combo()

  def refresh_tracking_combo(self):
    if not hasattr(self, "cmb_tracking_hist"):
      return
    self.cmb_tracking_hist.blockSignals(True)
    self.cmb_tracking_hist.clear()
    for item in self.tracking_history:
      tid = item.get("trackingId", "")
      note = item.get("note", "")
      self.cmb_tracking_hist.addItem(f"{tid} ({note})" if note else tid, tid)
    self.cmb_tracking_hist.blockSignals(False)

  def save_all_settings(self, silent=True):
    data = {
        "accounts": self.accounts_data,
        "min_price": self.min_price_spin.value(),
        "max_price": self.max_price_spin.value(),
        "pages": self.pages_spin.value(),
        "shipping": self.shipping_spin.value(),
        "commission": self.commission_spin.value(),
        "prime_only": self.chk_prime.isChecked(),
        "headless": self.chk_headless.isChecked(),
        "auto_discovery": self.chk_auto_discovery.isChecked(),
        "auto_push_hb": self.chk_auto_push_hb.isChecked(),
        "default_hb_cat_id": self.default_hb_cat_spin.value(),
        "batch_size": self.batch_size_spin.value(),
        "tiers": self.get_current_tiers(),
        "proxies": self.txt_proxies.toPlainText(),
        "sched_enabled": self.chk_enable_sched.isChecked(),
        "sched_time": self.txt_sched_time.text().strip(),
        "github_repo": self.txt_gh_repo.text().strip(),
        "github_branch": self.txt_gh_branch.text().strip(),
        "github_token": self.txt_gh_token.text().strip(),
        "github_files": self.txt_gh_files.text().strip(),
    }
    try:
      with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
      if not silent:
        self.append_log(
            "💾 Tüm mağazalar, şifreler, GitHub ve tarama ayarları"
            f" '{SETTINGS_FILE}' dosyasına kaydedildi."
        )
    except Exception as e:
      self.append_log(f"⚠️ Ayar kayıt hatası: {e}")

  def load_all_settings(self):
    if not os.path.exists(SETTINGS_FILE):
      return
    try:
      with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
        data = json.load(f)
      if not isinstance(data, dict):
        return
      accs = data.get("accounts")
      if isinstance(accs, list):
        self.accounts_data = [dict(a) for a in accs if isinstance(a, dict)]
        self.refresh_accounts_table()

      if "min_price" in data:
        self.min_price_spin.setValue(float(data["min_price"]))
      if "max_price" in data:
        self.max_price_spin.setValue(float(data["max_price"]))
      if "pages" in data:
        self.pages_spin.setValue(int(data["pages"]))
      if "shipping" in data:
        self.shipping_spin.setValue(float(data["shipping"]))
      if "commission" in data:
        self.commission_spin.setValue(float(data["commission"]))
      if "prime_only" in data:
        self.chk_prime.setChecked(bool(data["prime_only"]))
      if "headless" in data:
        self.chk_headless.setChecked(bool(data["headless"]))
      if "auto_discovery" in data:
        self.chk_auto_discovery.setChecked(bool(data["auto_discovery"]))
      if "auto_push_hb" in data:
        self.chk_auto_push_hb.setChecked(bool(data["auto_push_hb"]))
      if "default_hb_cat_id" in data:
        self.default_hb_cat_spin.setValue(int(data["default_hb_cat_id"]))
      if "batch_size" in data:
        self.batch_size_spin.setValue(int(data["batch_size"]))
      if "proxies" in data:
        self.txt_proxies.setPlainText(str(data["proxies"]))
      if "sched_enabled" in data:
        self.chk_enable_sched.setChecked(bool(data["sched_enabled"]))
      if "sched_time" in data:
        self.txt_sched_time.setText(str(data["sched_time"]))
      if "github_repo" in data:
        self.txt_gh_repo.setText(str(data["github_repo"]))
      if "github_branch" in data:
        self.txt_gh_branch.setText(str(data["github_branch"]) or "main")
      if "github_token" in data:
        self.txt_gh_token.setText(str(data["github_token"]))
      if "github_files" in data:
        self.txt_gh_files.setText(str(data["github_files"]))
      self.refresh_tracking_combo()
    except Exception as e:
      self.append_log(f"⚠️ Ayar yükleme uyarısı: {e}")

  def initUI(self):
    root_widget = QWidget()
    root_layout = QVBoxLayout(root_widget)
    tabs = QTabWidget()
    root_layout.addWidget(tabs, stretch=3)

    # SEKME 1: ANA İŞLEM
    tab_main = QWidget()
    main_layout = QVBoxLayout()

    cfg_group = QGroupBox(
        "Gelişmiş Tarama, Fiyatlandırma ve Canlı HB Aktarım Ayarları"
    )
    cfg_layout = QGridLayout()
    self.min_price_spin = QDoubleSpinBox()
    self.min_price_spin.setMaximum(50000.0)
    self.min_price_spin.setValue(100.0)
    self.max_price_spin = QDoubleSpinBox()
    self.max_price_spin.setMaximum(500000.0)
    self.max_price_spin.setValue(250000.0)
    self.pages_spin = QSpinBox()
    self.pages_spin.setRange(1, 400)
    self.pages_spin.setValue(15)
    self.shipping_spin = QDoubleSpinBox()
    self.shipping_spin.setValue(40.0)
    self.commission_spin = QDoubleSpinBox()
    self.commission_spin.setValue(15.0)
    self.default_hb_cat_spin = QSpinBox()
    self.default_hb_cat_spin.setRange(0, 999999999)
    self.default_hb_cat_spin.setValue(0)
    self.batch_size_spin = QSpinBox()
    self.batch_size_spin.setRange(1, 100)
    self.batch_size_spin.setValue(10)

    cfg_layout.addWidget(QLabel("Min Alış (TL):"), 0, 0)
    cfg_layout.addWidget(self.min_price_spin, 0, 1)
    cfg_layout.addWidget(QLabel("Max Alış (TL):"), 0, 2)
    cfg_layout.addWidget(self.max_price_spin, 0, 3)
    cfg_layout.addWidget(QLabel("Kategori Başı Sayfa:"), 1, 0)
    cfg_layout.addWidget(self.pages_spin, 1, 1)
    cfg_layout.addWidget(QLabel("Kargo (TL):"), 1, 2)
    cfg_layout.addWidget(self.shipping_spin, 1, 3)
    cfg_layout.addWidget(QLabel("Komisyon (%):"), 2, 0)
    cfg_layout.addWidget(self.commission_spin, 2, 1)
    cfg_layout.addWidget(QLabel("Alternatif Yedek HB ID (0=Oto):"), 2, 2)
    cfg_layout.addWidget(self.default_hb_cat_spin, 2, 3)

    self.chk_prime = QCheckBox("Sadece Prime Ürünler")
    cfg_layout.addWidget(self.chk_prime, 3, 0)
    self.chk_headless = QCheckBox("Gizli Mod (Headless)")
    self.chk_headless.setChecked(False)
    cfg_layout.addWidget(self.chk_headless, 3, 1)
    self.chk_auto_discovery = QCheckBox("Otomatik Kategori Keşfi")
    self.chk_auto_discovery.setChecked(True)
    cfg_layout.addWidget(self.chk_auto_discovery, 3, 2)
    self.chk_auto_push_hb = QCheckBox(
        "Eşleşenleri HB'ye Canlı Gönder (multipart)"
    )
    self.chk_auto_push_hb.setChecked(True)
    cfg_layout.addWidget(self.chk_auto_push_hb, 3, 3)

    cfg_layout.addWidget(QLabel("HB Paket Boyutu (Batch):"), 4, 0)
    cfg_layout.addWidget(self.batch_size_spin, 4, 1)
    btn_save_cfg = QPushButton("💾 Tüm Ayarları Kaydet")
    btn_save_cfg.clicked.connect(lambda: self.save_all_settings(silent=False))
    cfg_layout.addWidget(btn_save_cfg, 4, 2, 1, 2)

    cfg_group.setLayout(cfg_layout)
    main_layout.addWidget(cfg_group)

    tier_group = QGroupBox("Kademeli Fiyat Çarpanları (Markup Tiers)")
    tier_layout = QGridLayout()
    tier_layout.addWidget(QLabel("0 - 300 TL:"), 0, 0)
    self.tier1_spin = QDoubleSpinBox()
    self.tier1_spin.setValue(2.8)
    tier_layout.addWidget(self.tier1_spin, 0, 1)
    tier_layout.addWidget(QLabel("301 - 1000 TL:"), 0, 2)
    self.tier2_spin = QDoubleSpinBox()
    self.tier2_spin.setValue(2.4)
    tier_layout.addWidget(self.tier2_spin, 0, 3)
    tier_layout.addWidget(QLabel("1001 - 3000 TL:"), 1, 0)
    self.tier3_spin = QDoubleSpinBox()
    self.tier3_spin.setValue(2.0)
    tier_layout.addWidget(self.tier3_spin, 1, 1)
    tier_layout.addWidget(QLabel("3001 - 5000 TL:"), 1, 2)
    self.tier4_spin = QDoubleSpinBox()
    self.tier4_spin.setValue(1.8)
    tier_layout.addWidget(self.tier4_spin, 1, 3)
    tier_layout.addWidget(QLabel("5000+ TL Varsayılan:"), 2, 0)
    self.tier_default_spin = QDoubleSpinBox()
    self.tier_default_spin.setValue(1.5)
    tier_layout.addWidget(self.tier_default_spin, 2, 1)
    tier_group.setLayout(tier_layout)
    main_layout.addWidget(tier_group)

    proxy_group = QGroupBox("Akıllı Proxy Havuzu (Her satıra bir proxy)")
    proxy_layout = QVBoxLayout()
    self.txt_proxies = QTextEdit()
    self.txt_proxies.setMaximumHeight(45)
    proxy_layout.addWidget(self.txt_proxies)
    proxy_group.setLayout(proxy_layout)
    main_layout.addWidget(proxy_group)

    counter_group = QGroupBox("Canlı İstatistik")
    counter_layout = QHBoxLayout()
    self.lbl_counter_value = QLabel("0")
    self.lbl_counter_value.setFont(QFont("Arial", 16, QFont.Weight.Bold))
    self.lbl_counter_value.setStyleSheet("color: #4ade80;")
    counter_layout.addWidget(QLabel("İşlenen Ürün:"))
    counter_layout.addWidget(self.lbl_counter_value)
    counter_group.setLayout(counter_layout)
    main_layout.addWidget(counter_group)

    self.progress_bar = QProgressBar()
    self.progress_bar.setValue(0)
    main_layout.addWidget(self.progress_bar)

    btn_layout = QHBoxLayout()
    self.btn_start = QPushButton("🚀 Taramayı, Eşleştirmeyi ve Gönderimi Başlat")
    self.btn_start.setStyleSheet(
        "font-weight: bold; background-color: #2e7d32; color: white; padding:"
        " 10px;"
    )
    self.btn_start.clicked.connect(self.start_scraping)
    self.btn_stop = QPushButton("⏹ Durdur")
    self.btn_stop.setStyleSheet(
        "font-weight: bold; background-color: #d32f2f; color: white; padding:"
        " 10px;"
    )
    self.btn_stop.setEnabled(False)
    self.btn_stop.clicked.connect(self.stop_all)
    btn_layout.addWidget(self.btn_start)
    btn_layout.addWidget(self.btn_stop)
    main_layout.addLayout(btn_layout)

    tab_main.setLayout(main_layout)
    tabs.addTab(tab_main, "Ana İşlem")

    # SEKME 2: CANLI MAĞAZA TEST & DURUM SORGULAMA
    tab_live = QWidget()
    live_layout = QVBoxLayout()
    live_box = QGroupBox(
        "Tekli Canlı Ürün Gönderimi (multipart/form-data), Hızlı Listeleme &"
        " Durum Sorgu"
    )
    live_grid = QGridLayout()

    self.cmb_live_store = QComboBox()
    self.txt_test_sku = QLineEdit()
    self.txt_test_ean = QLineEdit()
    self.txt_test_brand = QLineEdit()
    self.txt_test_title = QLineEdit()
    self.spin_test_cat_id = QSpinBox()
    self.spin_test_cat_id.setRange(0, 999999999)
    self.spin_test_price = QDoubleSpinBox()
    self.spin_test_price.setRange(0.01, 10000000.0)
    self.spin_test_price.setValue(199.90)
    self.spin_test_stock = QSpinBox()
    self.spin_test_stock.setRange(0, 100000)
    self.spin_test_stock.setValue(5)
    self.txt_test_desc = QLineEdit()
    self.txt_tracking_id = QLineEdit()
    self.cmb_tracking_hist = QComboBox()
    self.cmb_tracking_hist.currentIndexChanged.connect(
        self.on_tracking_hist_selected
    )

    live_grid.addWidget(QLabel("Hedef Mağaza:"), 0, 0)
    live_grid.addWidget(self.cmb_live_store, 0, 1)
    live_grid.addWidget(QLabel("HB CategoryID (0=Oto):"), 0, 2)
    live_grid.addWidget(self.spin_test_cat_id, 0, 3)
    live_grid.addWidget(QLabel("Merchant SKU:"), 1, 0)
    live_grid.addWidget(self.txt_test_sku, 1, 1)
    live_grid.addWidget(QLabel("Barkod (EAN-13):"), 1, 2)
    live_grid.addWidget(self.txt_test_ean, 1, 3)
    live_grid.addWidget(QLabel("Marka:"), 2, 0)
    live_grid.addWidget(self.txt_test_brand, 2, 1)
    live_grid.addWidget(QLabel("Ürün Adı:"), 2, 2)
    live_grid.addWidget(self.txt_test_title, 2, 3)
    live_grid.addWidget(QLabel("Fiyat (TL):"), 3, 0)
    live_grid.addWidget(self.spin_test_price, 3, 1)
    live_grid.addWidget(QLabel("Stok:"), 3, 2)
    live_grid.addWidget(self.spin_test_stock, 3, 3)
    live_grid.addWidget(QLabel("Açıklama:"), 4, 0)
    live_grid.addWidget(self.txt_test_desc, 4, 1, 1, 3)

    live_btns = QHBoxLayout()
    btn_gen_test = QPushButton("🎲 Sentetik Kod Üret")
    btn_gen_test.clicked.connect(self.on_generate_test_codes)
    btn_send_single = QPushButton("📤 Tekli Yeni Ürün Gönder (multipart)")
    btn_send_single.clicked.connect(self.on_send_single_live_import)
    btn_fast_list = QPushButton("⚡ Hızlı Listele (fastlisting)")
    btn_fast_list.clicked.connect(self.on_send_fast_listing)
    btn_inv_upd = QPushButton("📦 Stok/Fiyat Güncelle")
    btn_inv_upd.clicked.connect(self.on_send_inventory_update)
    for b in (btn_gen_test, btn_send_single, btn_fast_list, btn_inv_upd):
      live_btns.addWidget(b)
    live_grid.addLayout(live_btns, 5, 0, 1, 4)

    live_grid.addWidget(QLabel("Tracking ID:"), 6, 0)
    live_grid.addWidget(self.txt_tracking_id, 6, 1)
    live_grid.addWidget(self.cmb_tracking_hist, 6, 2)
    btn_check_tid = QPushButton("📡 Durum Sorgula")
    btn_check_tid.clicked.connect(self.on_check_tracking_status)
    live_grid.addWidget(btn_check_tid, 6, 3)

    live_box.setLayout(live_grid)
    live_layout.addWidget(live_box)
    live_layout.addStretch()
    tab_live.setLayout(live_layout)
    tabs.addTab(tab_live, "Canlı Mağaza & Test")

    # SEKME 3: REPRICER
    tab_repricer = QWidget()
    rep_layout = QVBoxLayout()
    rep_group = QGroupBox(
        "Otomatik Fiyat Güncelleyici, Formatlayıcı ve Stok Takibi (Repricer)"
    )
    rep_form = QGridLayout()

    rep_form.addWidget(QLabel("Katalog Dosyası (Excel):"), 0, 0)
    self.txt_rep_path = QLineEdit("hepsiburada_katalog.xlsx")
    rep_form.addWidget(self.txt_rep_path, 0, 1)
    btn_browse_rep = QPushButton("Dosya Seç")
    btn_browse_rep.clicked.connect(self.browse_repricer_file)
    rep_form.addWidget(btn_browse_rep, 0, 2)

    self.chk_rep_sync_hb = QCheckBox(
        "Değişiklikleri Kayıtlı Hepsiburada Mağazalarına API ile Gönder"
    )
    self.chk_rep_sync_hb.setChecked(True)
    rep_form.addWidget(self.chk_rep_sync_hb, 1, 0, 1, 3)

    self.btn_run_rep = QPushButton(
        "🔄 Repricer'ı Başlat (Formatla, Eşleştir ve Güncelle)"
    )
    self.btn_run_rep.setStyleSheet(
        "background-color: #1976d2; color: white; font-weight: bold; padding:"
        " 10px;"
    )
    self.btn_run_rep.clicked.connect(self.start_repricer)
    rep_form.addWidget(self.btn_run_rep, 2, 0, 1, 3)

    rep_group.setLayout(rep_form)
    rep_layout.addWidget(rep_group)
    rep_layout.addStretch()
    tab_repricer.setLayout(rep_layout)
    tabs.addTab(tab_repricer, "Repricer")

    # SEKME 4: KATEGORİLER & HB KATEGORİ HAVUZU
    tab_categories = QWidget()
    cat_main_layout = QVBoxLayout()

    hb_cat_bar = QHBoxLayout()
    self.btn_fetch_hb_cats = QPushButton(
        "🌳 API ile HB Kategorilerini Senkronize Et"
    )
    self.btn_fetch_hb_cats.clicked.connect(self.on_fetch_hb_categories)
    btn_rematch_excel = QPushButton(
        "🔗 Kayıtlı Ürünleri Formatla & Havuzla Eşleştir"
    )
    btn_rematch_excel.clicked.connect(self.on_rematch_excel_with_pool)
    btn_select_all_cats = QPushButton("☑ Tümünü Seç")
    btn_select_all_cats.clicked.connect(
        lambda: self.toggle_all_categories(True)
    )
    btn_deselect_all_cats = QPushButton("☐ Seçimi Kaldır")
    btn_deselect_all_cats.clicked.connect(
        lambda: self.toggle_all_categories(False)
    )
    for b in (
        self.btn_fetch_hb_cats,
        btn_rematch_excel,
        btn_select_all_cats,
        btn_deselect_all_cats,
    ):
      hb_cat_bar.addWidget(b)
    cat_main_layout.addLayout(hb_cat_bar)

    pool_add_box = QGroupBox(
        "HB Kategori Havuzu (hb_categories.json) ve Özellik Sorgu Araçları"
    )
    pool_add_grid = QGridLayout(pool_add_box)
    self.lbl_pool_info = QLabel(
        f"HB Kategori Havuzu: {len(self.hb_pool)} aktif kategori"
        f" ({HB_CATEGORIES_FILE})"
    )
    self.txt_pool_id = QLineEdit()
    self.txt_pool_id.setPlaceholderText("HB Kategori ID (ör. 234329)")
    self.txt_pool_name = QLineEdit()
    self.txt_pool_name.setPlaceholderText("HB Kategori Adı / Yolu")
    btn_add_pool = QPushButton("➕ Havuza Ekle")
    btn_add_pool.clicked.connect(self.on_add_category_to_pool)
    self.txt_attr_id = QLineEdit()
    self.txt_attr_id.setPlaceholderText(
        "Özellik ID (opsiyonel, değer çekmek için)"
    )
    btn_fetch_attrs = QPushButton("📋 Kategori Özelliklerini Çek (v2)")
    btn_fetch_attrs.clicked.connect(self.on_fetch_category_attrs_ui)

    pool_add_grid.addWidget(self.lbl_pool_info, 0, 0, 1, 5)
    pool_add_grid.addWidget(QLabel("ID:"), 1, 0)
    pool_add_grid.addWidget(self.txt_pool_id, 1, 1)
    pool_add_grid.addWidget(QLabel("Kategori Adı:"), 1, 2)
    pool_add_grid.addWidget(self.txt_pool_name, 1, 3)
    pool_add_grid.addWidget(btn_add_pool, 1, 4)
    pool_add_grid.addWidget(QLabel("Özellik ID:"), 2, 0)
    pool_add_grid.addWidget(self.txt_attr_id, 2, 1, 1, 2)
    pool_add_grid.addWidget(btn_fetch_attrs, 2, 3, 1, 2)
    cat_main_layout.addWidget(pool_add_box)

    cat_group = QGroupBox("Devasa Kategori ve Niş Havuzu (Seçtikleriniz Taranır)")
    cat_scroll = QScrollArea()
    cat_scroll.setWidgetResizable(True)
    cat_scroll_content = QWidget()
    self.cat_grid = QVBoxLayout(cat_scroll_content)
    self.populate_categories_ui()
    cat_scroll.setWidget(cat_scroll_content)

    inner_c_layout = QVBoxLayout()
    inner_c_layout.addWidget(cat_scroll)
    cat_group.setLayout(inner_c_layout)
    cat_main_layout.addWidget(cat_group)
    tab_categories.setLayout(cat_main_layout)
    tabs.addTab(tab_categories, "Kategoriler")

    # SEKME 5: ZAMANLAYICI
    tab_scheduler = QWidget()
    sched_layout = QVBoxLayout()
    sched_group = QGroupBox("Oto-Pilot Günlük Zamanlayıcı (Cron Scheduler)")
    sched_form = QGridLayout()

    self.chk_enable_sched = QCheckBox("Günlük Otomatik Çalışmayı Aktif Et")
    sched_form.addWidget(self.chk_enable_sched, 0, 0, 1, 2)
    sched_form.addWidget(QLabel("Çalıştırılacak Saat (HH:MM):"), 1, 0)
    self.txt_sched_time = QLineEdit("03:00")
    sched_form.addWidget(self.txt_sched_time, 1, 1)

    sched_group.setLayout(sched_form)
    sched_layout.addWidget(sched_group)
    sched_layout.addStretch()
    tab_scheduler.setLayout(sched_layout)
    tabs.addTab(tab_scheduler, "Zamanlayıcı")

    # SEKME 6: ÇOKLU MAĞAZA API
    tab_multiacct = QWidget()
    multiacct_layout = QVBoxLayout()
    acct_group = QGroupBox(
        "Hepsiburada Çoklu Mağaza Yönetimi (Şifreler Otomatik Kaydedilir)"
    )
    acct_form = QGridLayout()
    acct_form.addWidget(QLabel("Mağaza Adı:"), 0, 0)
    self.txt_acc_name = QLineEdit()
    acct_form.addWidget(self.txt_acc_name, 0, 1)
    acct_form.addWidget(QLabel("Merchant ID:"), 0, 2)
    self.txt_acc_mid = QLineEdit()
    acct_form.addWidget(self.txt_acc_mid, 0, 3)
    acct_form.addWidget(QLabel("API Kullanıcı:"), 1, 0)
    self.txt_acc_usr = QLineEdit()
    acct_form.addWidget(self.txt_acc_usr, 1, 1)
    acct_form.addWidget(QLabel("API Şifre/Token:"), 1, 2)
    self.txt_acc_pwd = QLineEdit()
    self.txt_acc_pwd.setEchoMode(QLineEdit.EchoMode.Password)
    acct_form.addWidget(self.txt_acc_pwd, 1, 3)
    acct_form.addWidget(QLabel("User-Agent:"), 2, 0)
    self.txt_acc_ua = QLineEdit("meridianretail_dev")
    acct_form.addWidget(self.txt_acc_ua, 2, 1)
    acct_form.addWidget(QLabel("Ortam:"), 2, 2)
    self.cmb_acc_env = QComboBox()
    self.cmb_acc_env.addItems(["LIVE", "SIT"])
    acct_form.addWidget(self.cmb_acc_env, 2, 3)

    btn_add_acc = QPushButton("➕ Mağaza Ekle / Güncelle")
    btn_add_acc.setStyleSheet(
        "background-color: #2e7d32; color: white; font-weight: bold;"
    )
    btn_add_acc.clicked.connect(self.add_account)
    btn_del_acc = QPushButton("🗑️ Seçili Mağazayı Sil")
    btn_del_acc.clicked.connect(self.remove_selected_account)
    acct_form.addWidget(btn_add_acc, 3, 1)
    acct_form.addWidget(btn_del_acc, 3, 3)
    acct_group.setLayout(acct_form)
    multiacct_layout.addWidget(acct_group)

    self.table_accs = QTableWidget()
    self.table_accs.setColumnCount(5)
    self.table_accs.setHorizontalHeaderLabels(
        ["Mağaza Adı", "Merchant ID", "Kullanıcı", "Ortam", "User-Agent"]
    )
    multiacct_layout.addWidget(self.table_accs)
    tab_multiacct.setLayout(multiacct_layout)
    tabs.addTab(tab_multiacct, "Çoklu Mağaza API")

    # SEKME 7: GITHUB YEDEKLEME & SENKRONİZASYON
    tab_github = QWidget()
    gh_layout = QVBoxLayout()
    gh_box = QGroupBox(
        "GitHub Kod & Katalog Yedekleme (API veya Yerel Git Push)"
    )
    gh_grid = QGridLayout()

    self.txt_gh_repo = QLineEdit()
    self.txt_gh_repo.setPlaceholderText("kullanici_adi/repo_adi")
    self.txt_gh_branch = QLineEdit("main")
    self.txt_gh_token = QLineEdit()
    self.txt_gh_token.setEchoMode(QLineEdit.EchoMode.Password)
    self.txt_gh_token.setPlaceholderText("GitHub Personal Access Token (ghp_...)")
    self.txt_gh_files = QLineEdit(
        "bot.py, hb_categories.json, hb_category_attributes.json,"
        " hepsiburada_katalog.xlsx, integrator.json"
    )
    self.txt_gh_commit = QLineEdit("Bot ve katalog yedekleme")

    gh_grid.addWidget(QLabel("GitHub Repo:"), 0, 0)
    gh_grid.addWidget(self.txt_gh_repo, 0, 1)
    gh_grid.addWidget(QLabel("Branch:"), 0, 2)
    gh_grid.addWidget(self.txt_gh_branch, 0, 3)
    gh_grid.addWidget(QLabel("GitHub Token:"), 1, 0)
    gh_grid.addWidget(self.txt_gh_token, 1, 1)
    gh_grid.addWidget(QLabel("Commit Mesajı:"), 1, 2)
    gh_grid.addWidget(self.txt_gh_commit, 1, 3)
    gh_grid.addWidget(QLabel("Yedeklenecek Dosyalar:"), 2, 0)
    gh_grid.addWidget(self.txt_gh_files, 2, 1, 1, 3)

    gh_btn_row = QHBoxLayout()
    btn_gh_save = QPushButton("💾 GitHub Ayarlarını Kaydet")
    btn_gh_save.clicked.connect(lambda: self.save_all_settings(silent=False))
    btn_gh_api_push = QPushButton("☁️ GitHub API ile Yedekle (Token ile)")
    btn_gh_api_push.setStyleSheet(
        "background-color: #2563eb; color: white; font-weight: bold;"
    )
    btn_gh_api_push.clicked.connect(self.on_github_api_push)
    btn_gh_cli_push = QPushButton("⬆️ Git CLI ile Push (git add/commit/push)")
    btn_gh_cli_push.clicked.connect(self.on_github_cli_push)
    for b in (btn_gh_save, btn_gh_api_push, btn_gh_cli_push):
      gh_btn_row.addWidget(b)
    gh_grid.addLayout(gh_btn_row, 3, 0, 1, 4)

    gh_note = QLabel(
        "<i>Not: API şifrelerinizin yer aldığı 'hb_bot_settings.json' güvenlik"
        " nedeniyle GitHub'a gönderilmez.</i>"
    )
    gh_note.setStyleSheet("color: #9ba7b4;")
    gh_grid.addWidget(gh_note, 4, 0, 1, 4)

    gh_box.setLayout(gh_grid)
    gh_layout.addWidget(gh_box)
    gh_layout.addStretch()
    tab_github.setLayout(gh_layout)
    tabs.addTab(tab_github, "GitHub Yedekleme")

    # TÜM SEKMELERİN ALTINDA GÖRÜNÜR SABİT CANLI LOG PANELİ
    log_group = QGroupBox(
        "Canlı İşlem ve API Günlüğü (Tüm Sekmelerde Görünür)"
    )
    log_layout = QVBoxLayout(log_group)
    self.log_box = QTextEdit()
    self.log_box.setReadOnly(True)
    self.log_box.setMinimumHeight(140)
    self.log_box.setMaximumHeight(200)
    self.log_box.setStyleSheet(
        "background-color: #0b0e14; color: #00ff66; font-family: Consolas;"
    )
    btn_clear_log = QPushButton("🧹 Logu Temizle")
    btn_clear_log.clicked.connect(self.log_box.clear)
    log_layout.addWidget(self.log_box)
    log_layout.addWidget(btn_clear_log, alignment=Qt.AlignmentFlag.AlignRight)
    root_layout.addWidget(log_group, stretch=1)

    self.setCentralWidget(root_widget)

  def refresh_accounts_table(self):
    self.table_accs.setRowCount(len(self.accounts_data))
    self.cmb_live_store.clear()
    for i, acc in enumerate(self.accounts_data):
      self.table_accs.setItem(i, 0, QTableWidgetItem(acc.get("name", "")))
      self.table_accs.setItem(
          i, 1, QTableWidgetItem(acc.get("merchant_id", ""))
      )
      self.table_accs.setItem(i, 2, QTableWidgetItem(acc.get("username", "")))
      self.table_accs.setItem(
          i, 3, QTableWidgetItem(acc.get("environment", "LIVE"))
      )
      self.table_accs.setItem(
          i, 4, QTableWidgetItem(acc.get("user_agent", "meridianretail_dev"))
      )
      self.cmb_live_store.addItem(
          f"{acc.get('name', '')} [{acc.get('environment', 'LIVE')}]", i
      )

  def get_active_live_account(self) -> dict | None:
    if not self.accounts_data:
      return None
    idx = self.cmb_live_store.currentIndex()
    if 0 <= idx < len(self.accounts_data):
      return self.accounts_data[idx]
    return self.accounts_data[0]

  def toggle_all_categories(self, state: bool):
    for cb in self.cat_checkboxes.values():
      cb.setChecked(state)

  def populate_categories_ui(self):
    for i in reversed(range(self.cat_grid.count())):
      item = self.cat_grid.itemAt(i)
      if item and item.widget():
        item.widget().setParent(None)

    self.cat_checkboxes = {}
    for cname, curl in self.category_links.items():
      cb = QCheckBox(f"{cname} -> ({curl})")
      cb.setChecked(True)
      self.cat_checkboxes[cname] = cb
      self.cat_grid.addWidget(cb)

  def add_discovered_category_to_ui(self, name, url):
    if name not in self.category_links:
      self.category_links[name] = url
      cb = QCheckBox(f"{name} -> ({url})")
      cb.setChecked(True)
      self.cat_checkboxes[name] = cb
      self.cat_grid.addWidget(cb)

  def on_add_category_to_pool(self):
    raw_id = self.txt_pool_id.text().strip()
    name = self.txt_pool_name.text().strip()
    if not raw_id.isdigit() or not name:
      QMessageBox.warning(
          self, "Uyarı", "Geçerli sayısal Kategori ID ve Kategori Adı girin!"
      )
      return
    cid = int(raw_id)
    updated = False
    for item in self.hb_pool:
      if int(item.get("id", 0)) == cid:
        item["name"] = name
        item["path"] = name
        item["norm_name"] = normalize_cat_text(name)
        item["norm_path"] = normalize_cat_text(name)
        updated = True
        break
    if not updated:
      self.hb_pool.append({
          "id": cid,
          "name": name,
          "path": name,
          "norm_name": normalize_cat_text(name),
          "norm_path": normalize_cat_text(name),
      })
    save_hb_categories_pool(self.hb_pool)
    self.refresh_pool_status_label()
    self.txt_pool_id.clear()
    self.txt_pool_name.clear()
    self.append_log(
        f"➕ Kategori havuza eklendi: {cid} -> {name} (Toplam: {len(self.hb_pool)})"
    )

  def on_fetch_category_attrs_ui(self):
    acc = self.get_active_live_account()
    if not acc:
      QMessageBox.warning(
          self, "Uyarı", "Önce 'Çoklu Mağaza API' sekmesinden mağaza ekleyin!"
      )
      return
    raw_cid = self.txt_pool_id.text().strip()
    cid = (
        int(raw_cid)
        if raw_cid.isdigit()
        else int(self.default_hb_cat_spin.value())
    )
    if cid <= 0:
      cid, _ = match_hb_category(
          category_hint=self.txt_pool_name.text().strip(),
          title_hint=self.txt_pool_name.text().strip(),
          hb_categories=self.hb_pool,
      )
    attr_id = self.txt_attr_id.text().strip()

    def worker():
      try:
        client = HepsiburadaMPOPClient(
            merchant_id=acc.get("merchant_id", ""),
            username=acc.get("username", ""),
            password=acc.get("password", ""),
            user_agent=acc.get("user_agent", "meridianretail_dev"),
            environment=acc.get("environment", "LIVE"),
            log_cb=self.api_log_signal.emit,
        )
        client.fetch_category_attributes(cid)
        if attr_id:
          client.fetch_attribute_values(cid, attr_id)
      except Exception as exc:
        self.api_log_signal.emit(f"❌ Özellik çekme hatası: {exc}")

    threading.Thread(target=worker, daemon=True).start()

  def on_rematch_excel_with_pool(self):
    excel_path = self.txt_rep_path.text().strip() or "hepsiburada_katalog.xlsx"
    if not os.path.exists(excel_path):
      self.append_log(
          f"ℹ️ '{excel_path}' henüz oluşturulmamış; havuz hazır"
          f" ({len(self.hb_pool)} kategori), tarama/gönderimde otomatik"
          " uygulanacak."
      )
      return
    self.hb_pool = load_hb_categories()
    self.refresh_pool_status_label()
    fallback_id = int(self.default_hb_cat_spin.value())

    try:
      xls = pd.ExcelFile(excel_path)
      matched_cnt = 0
      total_cnt = 0
      sheets_out = {}
      for sh in xls.sheet_names:
        df = pd.read_excel(xls, sh)
        if (
            "ProductName" not in df.columns
            and "MerchantSKU" not in df.columns
        ):
          sheets_out[sh] = df
          continue
        norm_list = []
        for _, row in df.iterrows():
          total_cnt += 1
          norm_row = normalize_catalog_product_row(
              row.to_dict(),
              cat_hint=sh,
              hb_categories=self.hb_pool,
              default_shipping=self.shipping_spin.value(),
              default_commission=self.commission_spin.value(),
              fallback_cat_id=fallback_id,
          )
          if int(norm_row.get("HBCategoryId") or 0) > 0:
            matched_cnt += 1
          norm_list.append(norm_row)
        sheets_out[sh] = pd.DataFrame(norm_list)

      with pd.ExcelWriter(excel_path, engine="openpyxl") as writer:
        for sh, df in sheets_out.items():
          df.to_excel(
              writer,
              sheet_name=re.sub(r'[\\/*?:"[\]]', "_", str(sh))[:31],
              index=False,
          )

      self.append_log(
          "🔗 Formatlama ve kategori eşleştirme tamamlandı:"
          f" {matched_cnt}/{total_cnt} ürün kurala uygun hale getirildi."
      )
    except Exception as exc:
      self.append_log(f"❌ Excel eşleştirme hatası: {exc}")

  def browse_repricer_file(self):
    file_path, _ = QFileDialog.getOpenFileName(
        self, "Excel Katalog Seç", "./", "Excel Files (*.xlsx)"
    )
    if file_path:
      self.txt_rep_path.setText(file_path)

  def get_current_tiers(self):
    return {
        "limits": {
            300: self.tier1_spin.value(),
            1000: self.tier2_spin.value(),
            3000: self.tier3_spin.value(),
            5000: self.tier4_spin.value(),
        },
        "default": self.tier_default_spin.value(),
    }

  def start_repricer(self):
    excel_path = self.txt_rep_path.text().strip()
    if not os.path.exists(excel_path):
      QMessageBox.warning(
          self, "Hata", "Geçerli bir Excel katalog dosyası seçin!"
      )
      return

    self.btn_run_rep.setEnabled(False)
    self.progress_bar.setValue(0)

    self.repricer_thread = RepricerThread(
        excel_path=excel_path,
        shipping=self.shipping_spin.value(),
        commission_rate=self.commission_spin.value(),
        tiers=self.get_current_tiers(),
        headless_mode=self.chk_headless.isChecked(),
        accounts_list=self.accounts_data,
        sync_hb=self.chk_rep_sync_hb.isChecked(),
    )
    self.repricer_thread.log_signal.connect(self.append_log)
    self.repricer_thread.progress_signal.connect(self.progress_bar.setValue)
    self.repricer_thread.finished_signal.connect(
        lambda msg: (
            self.btn_run_rep.setEnabled(True),
            QMessageBox.information(
                self, "Bilgi", f"Repricer İşlemi: {msg}"
            ),
        )
    )
    self.repricer_thread.start()

  def add_account(self):
    name = self.txt_acc_name.text().strip()
    mid = self.txt_acc_mid.text().strip()
    usr = self.txt_acc_usr.text().strip()
    pwd = self.txt_acc_pwd.text().strip()
    ua = self.txt_acc_ua.text().strip() or "meridianretail_dev"
    env = self.cmb_acc_env.currentText().strip() or "LIVE"

    if not name or not mid or not usr or not pwd:
      QMessageBox.warning(self, "Hata", "Tüm alanları doldurun!")
      return

    new_entry = {
        "name": name,
        "merchant_id": mid,
        "username": usr,
        "password": pwd,
        "user_agent": ua,
        "environment": env,
    }
    updated = False
    for i, acc in enumerate(self.accounts_data):
      if acc.get("name") == name or acc.get("merchant_id") == mid:
        self.accounts_data[i] = new_entry
        updated = True
        break
    if not updated:
      self.accounts_data.append(new_entry)

    self.refresh_accounts_table()
    self.save_all_settings(silent=True)
    self.txt_acc_name.clear()
    self.txt_acc_mid.clear()
    self.txt_acc_usr.clear()
    self.txt_acc_pwd.clear()
    self.append_log(f"🏬 Mağaza kaydedildi: {name} [{env}]")
    QMessageBox.information(
        self, "Başarılı", "Mağaza ve şifre kalıcı olarak kaydedildi."
    )

  def remove_selected_account(self):
    row = self.table_accs.currentRow()
    if 0 <= row < len(self.accounts_data):
      removed = self.accounts_data.pop(row)
      self.refresh_accounts_table()
      self.save_all_settings(silent=True)
      self.append_log(f"🗑️ Mağaza silindi: {removed.get('name', '')}")

  def on_fetch_hb_categories(self):
    self.hb_pool = load_hb_categories()
    self.refresh_pool_status_label()
    acc = self.get_active_live_account()
    if not acc:
      self.append_log(
          f"✔ Gömülü/şablon kategori havuzu aktif ({len(self.hb_pool)} kayıt)."
      )
      return

    self.btn_fetch_hb_cats.setEnabled(False)
    self.append_log(
        f"⏳ [{acc.get('name', 'Mağaza')} | {acc.get('environment', 'LIVE')}]"
        " HB kategori havuzu senkronize ediliyor..."
    )

    def worker():
      try:
        client = HepsiburadaMPOPClient(
            merchant_id=acc.get("merchant_id", ""),
            username=acc.get("username", ""),
            password=acc.get("password", ""),
            user_agent=acc.get("user_agent", "meridianretail_dev"),
            environment=acc.get("environment", "LIVE"),
            log_cb=self.api_log_signal.emit,
        )
        pool = client.fetch_and_cache_categories()
        self.hb_pool = pool
        QTimer.singleShot(0, self.refresh_pool_status_label)
      except Exception as exc:
        self.api_log_signal.emit(
            f"❌ HB kategori havuzu senkronizasyon hatası: {exc}"
        )
      finally:
        QTimer.singleShot(0, lambda: self.btn_fetch_hb_cats.setEnabled(True))

    threading.Thread(target=worker, daemon=True).start()

  def on_github_api_push(self):
    self.save_all_settings(silent=True)
    repo = self.txt_gh_repo.text().strip()
    branch = self.txt_gh_branch.text().strip() or "main"
    token = self.txt_gh_token.text().strip()
    files = [
        x.strip() for x in self.txt_gh_files.text().split(",") if x.strip()
    ]
    msg = self.txt_gh_commit.text().strip()

    def worker():
      gh = GitHubSyncClient(
          repo=repo, branch=branch, token=token, log_cb=self.api_log_signal.emit
      )
      gh.push_files_via_api(files, msg)

    threading.Thread(target=worker, daemon=True).start()

  def on_github_cli_push(self):
    self.save_all_settings(silent=True)
    repo = self.txt_gh_repo.text().strip()
    branch = self.txt_gh_branch.text().strip() or "main"
    token = self.txt_gh_token.text().strip()
    msg = self.txt_gh_commit.text().strip()

    def worker():
      gh = GitHubSyncClient(
          repo=repo, branch=branch, token=token, log_cb=self.api_log_signal.emit
      )
      gh.run_git_cli_push(msg)

    threading.Thread(target=worker, daemon=True).start()

  def on_generate_test_codes(self):
    prefix = (
        re.sub(r"[^A-Za-z0-9]", "", tr_upper(self.txt_test_brand.text().strip()))[
            :6
        ]
        or "EFEF1"
    )
    suffix = "".join(random.choices(string.ascii_uppercase + string.digits, k=16))
    sku = f"{prefix}-{suffix}"
    ean = generate_valid_ean13("868")
    self.txt_test_sku.setText(sku)
    self.txt_test_ean.setText(ean)
    self.append_log(f"🎲 Kodlar hazırlandı -> SKU: {sku} | Barkod: {ean}")

  def on_send_single_live_import(self):
    acc = self.get_active_live_account()
    if not acc:
      QMessageBox.warning(
          self, "Uyarı", "Önce 'Çoklu Mağaza API' sekmesinden mağaza ekleyin!"
      )
      return

    sku = self.txt_test_sku.text().strip()
    ean = self.txt_test_ean.text().strip()
    if not sku or not is_valid_ean13(ean):
      self.on_generate_test_codes()
      sku = self.txt_test_sku.text().strip()
      ean = self.txt_test_ean.text().strip()

    brand = format_brand_rule_compliant(
        self.txt_test_brand.text().strip(), fallback="Belirtilmemiş"
    )
    title = format_product_title_rule_compliant(
        self.txt_test_title.text().strip(), brand=brand, fallback_sku=sku
    )
    desc = format_product_description_rule_compliant(
        self.txt_test_desc.text().strip(), title=title, brand=brand
    )

    cid = int(self.spin_test_cat_id.value()) or int(
        self.default_hb_cat_spin.value()
    )
    if cid <= 0:
      cid, cname = match_hb_category(
          category_hint=title,
          title_hint=title,
          hb_categories=self.hb_pool,
          fallback_id=0,
      )
      self.append_log(f"🧭 Otomatik Kategori Seçildi: {cid} ({cname})")

    payload = [{
        "categoryId": cid,
        "merchant": acc.get("merchant_id", ""),
        "attributes": {
            "merchantSku": sku,
            "VaryantGroupID": f"VG-{sku}",
            "Barcode": ean,
            "UrunAdi": title,
            "UrunAciklamasi": desc,
            "Marka": brand,
            "GarantiSuresi": 24,
            "kg": 1.0,
            "tax_vat_rate": 20,
            "price": round(float(self.spin_test_price.value()), 2),
            "stock": int(self.spin_test_stock.value()),
            "Image1": (
                "https://productimages.hepsiburada.net/s/27/552/10194862145586.jpg"
            ),
        },
    }]

    self.append_log(
        f"📤 Tekli ürün gönderiliyor (categoryId={cid}, marka={brand}): {sku}..."
    )

    def worker():
      try:
        client = HepsiburadaMPOPClient(
            merchant_id=acc.get("merchant_id", ""),
            username=acc.get("username", ""),
            password=acc.get("password", ""),
            user_agent=acc.get("user_agent", "meridianretail_dev"),
            environment=acc.get("environment", "LIVE"),
            log_cb=self.api_log_signal.emit,
        )
        ok, tid = client.import_products_multipart(payload)
        if ok and tid:
          self.tracking_added_signal.emit(tid, sku)
      except Exception as exc:
        self.api_log_signal.emit(f"❌ Tekli gönderim hatası: {exc}")

    threading.Thread(target=worker, daemon=True).start()

  def on_send_fast_listing(self):
    acc = self.get_active_live_account()
    if not acc:
      QMessageBox.warning(
          self, "Uyarı", "Önce 'Çoklu Mağaza API' sekmesinden mağaza ekleyin!"
      )
      return
    sku = self.txt_test_sku.text().strip()
    ean = self.txt_test_ean.text().strip()
    if not sku or not is_valid_ean13(ean):
      self.on_generate_test_codes()
      sku = self.txt_test_sku.text().strip()
      ean = self.txt_test_ean.text().strip()
    payload = [{
        "merchant": acc.get("merchant_id", ""),
        "merchantSku": sku,
        "hbSku": "",
        "barcode": ean,
        "price": round(float(self.spin_test_price.value()), 2),
        "stock": int(self.spin_test_stock.value()),
        "cargoCompany": "",
        "dispatchTime": 1,
    }]

    def worker():
      try:
        client = HepsiburadaMPOPClient(
            merchant_id=acc.get("merchant_id", ""),
            username=acc.get("username", ""),
            password=acc.get("password", ""),
            user_agent=acc.get("user_agent", "meridianretail_dev"),
            environment=acc.get("environment", "LIVE"),
            log_cb=self.api_log_signal.emit,
        )
        client.fast_listing(payload)
      except Exception as exc:
        self.api_log_signal.emit(f"❌ fastlisting hatası: {exc}")

    threading.Thread(target=worker, daemon=True).start()

  def on_send_inventory_update(self):
    acc = self.get_active_live_account()
    if not acc:
      QMessageBox.warning(
          self, "Uyarı", "Önce 'Çoklu Mağaza API' sekmesinden mağaza ekleyin!"
      )
      return
    sku = self.txt_test_sku.text().strip()
    if not sku:
      self.on_generate_test_codes()
      sku = self.txt_test_sku.text().strip()
    payload = [{
        "merchantSku": sku,
        "availableStock": int(self.spin_test_stock.value()),
        "price": round(float(self.spin_test_price.value()), 2),
    }]

    def worker():
      try:
        client = HepsiburadaMPOPClient(
            merchant_id=acc.get("merchant_id", ""),
            username=acc.get("username", ""),
            password=acc.get("password", ""),
            user_agent=acc.get("user_agent", "meridianretail_dev"),
            environment=acc.get("environment", "LIVE"),
            log_cb=self.api_log_signal.emit,
        )
        client.update_inventory(payload)
      except Exception as exc:
        self.api_log_signal.emit(f"❌ Stok/fiyat güncelleme hatası: {exc}")

    threading.Thread(target=worker, daemon=True).start()

  def on_tracking_hist_selected(self, idx: int):
    if idx >= 0:
      tid = self.cmb_tracking_hist.itemData(idx)
      if tid:
        self.txt_tracking_id.setText(str(tid))

  def on_check_tracking_status(self):
    acc = self.get_active_live_account()
    tid = self.txt_tracking_id.text().strip()
    if not acc or not tid:
      QMessageBox.warning(self, "Uyarı", "Mağaza ve Tracking ID girin!")
      return

    def worker():
      try:
        client = HepsiburadaMPOPClient(
            merchant_id=acc.get("merchant_id", ""),
            username=acc.get("username", ""),
            password=acc.get("password", ""),
            user_agent=acc.get("user_agent", "meridianretail_dev"),
            environment=acc.get("environment", "LIVE"),
            log_cb=self.api_log_signal.emit,
        )
        client.check_status(tid)
      except Exception as exc:
        self.api_log_signal.emit(f"❌ Durum sorgu hatası: {exc}")

    threading.Thread(target=worker, daemon=True).start()

  def check_scheduled_run(self):
    if self.chk_enable_sched.isChecked():
      current_time = datetime.now().strftime("%H:%M")
      if current_time == self.txt_sched_time.text().strip() and (
          not self.thread or not self.thread.isRunning()
      ):
        self.start_scraping()

  def start_scraping(self):
    selected_cats = {
        n: self.category_links[n]
        for n in self.category_links
        if self.cat_checkboxes.get(n) and self.cat_checkboxes[n].isChecked()
    }
    if not selected_cats:
      QMessageBox.warning(self, "Uyarı", "En az bir kategori seçmelisiniz!")
      return

    self.save_all_settings(silent=True)
    self.btn_start.setEnabled(False)
    self.btn_stop.setEnabled(True)
    self.lbl_counter_value.setText("0")
    self.progress_bar.setValue(0)

    self.thread = AsyncScraperThread(
        min_price=self.min_price_spin.value(),
        max_price=self.max_price_spin.value(),
        shipping=self.shipping_spin.value(),
        commission_rate=self.commission_spin.value(),
        stock=10,
        export_xml=True,
        export_excel=True,
        save_path="./",
        categories=selected_cats,
        max_pages=int(self.pages_spin.value()),
        custom_banned_words="cikolata, gida, genel marka",
        banned_brands="genel marka",
        tiers=self.get_current_tiers(),
        prime_only=self.chk_prime.isChecked(),
        max_delivery_days=15,
        target_zip="34000",
        headless_mode=self.chk_headless.isChecked(),
        price_compare=True,
        accounts_list=self.accounts_data,
        proxies_list=self.txt_proxies.toPlainText(),
        auto_discovery=self.chk_auto_discovery.isChecked(),
        auto_push_hb=self.chk_auto_push_hb.isChecked(),
        default_hb_category_id=self.default_hb_cat_spin.value(),
        batch_size=self.batch_size_spin.value(),
    )
    self.thread.log_signal.connect(self.append_log)
    self.thread.counter_signal.connect(
        lambda c: self.lbl_counter_value.setText(str(c))
    )
    self.thread.progress_signal.connect(self.progress_bar.setValue)
    self.thread.new_category_signal.connect(self.add_discovered_category_to_ui)
    self.thread.tracking_signal.connect(self.on_tracking_added_from_worker)
    self.thread.finished_signal.connect(self.on_scraping_finished)
    self.thread.start()

  def stop_all(self):
    if self.thread and self.thread.isRunning():
      self.thread.is_running = False
    if self.repricer_thread and self.repricer_thread.isRunning():
      self.repricer_thread.is_running = False
    self.btn_start.setEnabled(True)
    self.btn_stop.setEnabled(False)
    self.btn_run_rep.setEnabled(True)

  def on_scraping_finished(self, data, stats, msg):
    self.btn_start.setEnabled(True)
    self.btn_stop.setEnabled(False)
    self.progress_bar.setValue(100)
    dlg = SummaryDialog(stats, self)
    dlg.exec()


if __name__ == "__main__":
  app = QApplication(sys.argv)
  app.setStyleSheet(DARK_STYLESHEET)
  window = AmazonScraperApp()
  window.show()
  sys.exit(app.exec())