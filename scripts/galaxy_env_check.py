#!/usr/bin/env python3
"""Environment and active-nucleus check for one galaxy (PATTERNS.md, Amendment 2).

Cone-searches public survey catalogs at HEASARC (NVSS radio, eRASS1 / RASS /
XMM / Chandra X-ray) around a position and lists sources near the centre.
Neighbours for the isolation rule come from NED (near-position search).

Usage: python3 scripts/galaxy_env_check.py RA_DEG DEC_DEG [--match-arcsec 60]

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import base64
import math
import re
import struct
import sys
import urllib.parse
import urllib.request

TAP = "https://heasarc.gsfc.nasa.gov/xamin/vo/tap/sync"
CATS = [("nvss", "NVSS 1.4 GHz (Dec > -40)"), ("sumss", "SUMSS 843 MHz (Dec < -30)"),
        ("erass1main", "eROSITA eRASS1 (western Galactic half)"), ("rass2rxs", "ROSAT all-sky"),
        ("xmmssc", "XMM-Newton serendipitous"), ("csc", "Chandra source catalog")]


def sep(ra1, de1, ra2, de2):
    r = math.radians
    c = math.sin(r(de1)) * math.sin(r(de2)) + math.cos(r(de1)) * math.cos(r(de2)) * math.cos(r(ra1 - ra2))
    return math.degrees(math.acos(max(-1.0, min(1.0, c)))) * 3600


def cone(table, ra, dec, rad_deg):
    sql = (f"SELECT name,ra,dec FROM {table} WHERE "
           f"CONTAINS(POINT('ICRS',ra,dec),CIRCLE('ICRS',{ra},{dec},{rad_deg}))=1")
    data = urllib.parse.urlencode(dict(REQUEST="doQuery", LANG="ADQL", QUERY=sql)).encode()
    xml = urllib.request.urlopen(TAP, data, timeout=90).read().decode()
    if 'value="ERROR"' in xml:
        raise RuntimeError(re.search(r'ERROR">([^<]*)', xml).group(1))
    m = re.search(r'<STREAM encoding="base64">(.*?)</STREAM>', xml, re.S)
    out, b, i = [], base64.b64decode(m.group(1)) if m else b"", 0
    while i < len(b):  # VOTable BINARY: char* (int32 length + bytes), double, double
        n = struct.unpack(">i", b[i:i + 4])[0]
        name = b[i + 4:i + 4 + n].decode()
        i += 4 + n
        r2, d2 = struct.unpack(">dd", b[i:i + 16])
        i += 16
        out.append((sep(ra, dec, r2, d2), name))
    return sorted(out)


def main():
    ra, dec = float(sys.argv[1]), float(sys.argv[2])
    match = float(sys.argv[sys.argv.index("--match-arcsec") + 1]) if "--match-arcsec" in sys.argv else 60.0
    for t, label in CATS:
        try:
            s = cone(t, ra, dec, 0.5)
        except Exception as e:  # noqa: BLE001
            print(f"{label}: query failed ({str(e)[:80]})")
            continue
        hit = [x for x in s if x[0] < match]
        near = f"nearest {s[0][1]} at {s[0][0] / 60:.1f}'" if s else "no sources (no coverage or none detected)"
        print(f"{label}: {len(s)} sources within 30' (catalog works here)" if s else f"{label}: 0 within 30'",
              f"| {len(hit)} within {match:.0f}\" | {near}")


if __name__ == "__main__":
    main()
