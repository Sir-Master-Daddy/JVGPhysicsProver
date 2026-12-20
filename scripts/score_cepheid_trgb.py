#!/usr/bin/env python3
"""Score pre-registered test 2 (Cepheid versus TRGB distances), PATTERNS.md.

Usage: python3 scripts/score_cepheid_trgb.py NED-D.csv [--offline]

NED-D.csv is the NED-D master file (17.1.2, 2020; 41 MB, not in the repo):
https://ned.ipac.caltech.edu/Archive/Distances/NED30.5.1-D-17.1.2-20200415.csv NED replies (positions,
B magnitudes, velocities) are cached in
solvers/cepheid_trgb_ned_cache.json so the score is reproducible offline.
Neighbours (brighter, within 300 kpc projected and 300 km/s) come from RC3
(solvers/rc3_nearby.txt, HEASARC, cz < 2000 km/s). Predictions come from
solvers/cepheid_trgb_output.csv.

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import collections
import csv
import json
import math
import pathlib
import re
import statistics
import sys
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
CACHE = ROOT / "solvers" / "cepheid_trgb_ned_cache.json"
PRED = ROOT / "solvers" / "cepheid_trgb_output.csv"
LMC_MU = 18.477
BETA = 0.464
MERGE = {"ARP 244": "NGC 4038", "NGC 4039": "NGC 4038"}
DROP = {"omega Cen"}
# 3D isolation anchors: (RA, Dec, distance modulus)
ANCHORS = {"MW": None, "M31": (10.6847, 41.2690, 24.45), "M33": (23.4621, 30.6599, 24.67)}


def fetch(url, timeout=180, tries=4):
    import time
    for i in range(tries):
        try:
            return urllib.request.urlopen(url, timeout=timeout).read().decode("latin-1")
        except Exception:  # noqa: BLE001
            if i == tries - 1:
                raise
            time.sleep(5 * (i + 1))


def ned_main(name):
    url = ("https://ned.ipac.caltech.edu/cgi-bin/objsearch?" +
           urllib.parse.urlencode({"objname": name, "extend": "no", "of": "ascii_tab"}))
    txt = fetch(url)
    lines = [ln for ln in txt.splitlines() if ln.startswith("1\t")]
    if not lines:
        return None
    f = lines[0].split("\t")
    mag = re.match(r"\s*([0-9.]+)", f[8])
    vel = f[5].strip()
    return dict(name=f[1], ra=float(f[2]), dec=float(f[3]), mag=float(mag.group(1)) if mag else None,
                magfilt=f[8].strip(), vel=float(vel) if vel else None)


def load_rc3():
    out = []
    for ln in (ROOT / "solvers" / "rc3_nearby.txt").read_text().splitlines()[1:]:
        f = [x.strip() for x in ln.split("|")]
        if len(f) < 8:
            continue
        num = lambda x: None if x in ("", "null") else float(x)
        out.append(dict(name=f[0] if f[0] != "null" else f[1], ra=float(f[2]), dec=float(f[3]),
                        mag=num(f[4]) if num(f[4]) is not None else num(f[5]),
                        vel=num(f[6]) if num(f[6]) is not None else num(f[7])))
    return out


RC3 = load_rc3()


def ang(ra1, de1, ra2, de2):
    r = math.radians
    c = math.sin(r(de1)) * math.sin(r(de2)) + math.cos(r(de1)) * math.cos(r(de2)) * math.cos(r(ra1 - ra2))
    return math.degrees(math.acos(max(-1.0, min(1.0, c))))


def _gc():
    d = 8.2  # kpc, Sun to Galactic centre (GRAVITY 2019); RA, Dec of Sgr A*
    r, de = math.radians(266.4168), math.radians(-29.0078)
    return (d * math.cos(de) * math.cos(r), d * math.cos(de) * math.sin(r), d * math.sin(de))


def xyz(ra, dec, mu):
    d = 10 ** (mu / 5 + 1) / 1e3  # kpc
    r, de = math.radians(ra), math.radians(dec)
    return (d * math.cos(de) * math.cos(r), d * math.cos(de) * math.sin(r), d * math.sin(de))


def summarize(entries):
    mus = sorted(entries, key=lambda t: t[0])
    if len(mus) == 1:
        return mus[0][0], max(0.05, mus[0][1] or 0.05), 1
    vals = [m for m, _ in mus]
    q = statistics.quantiles(vals, n=100, method="inclusive")
    return statistics.median(vals), max(0.05, (q[83] - q[15]) / 2), len(vals)


def prediction(logm):
    rows = [r for r in csv.DictReader(open(PRED)) if abs(float(r["M_over_Mpl"]) - 5e-4) < 1e-9
            and abs(float(r["logM200"]) - logm) < 1e-9]
    a, b = float(rows[0]["dd_bench_n3"]), float(rows[0]["dd_bench_n4"])
    return (a + b) / 2, abs(a - b) / 2


def wmean(xs):
    w = [1 / e ** 2 for _, e in xs]
    m = sum(x * wi for (x, _), wi in zip(xs, w)) / sum(w)
    return m, 1 / math.sqrt(sum(w))


GC = None


def main():
    global GC
    GC = _gc()
    offline = "--offline" in sys.argv
    cache = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    rows = list(csv.reader(open(sys.argv[1], encoding="latin-1")))[13:]
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in rows:
        if r[0].strip() or r[7] not in ("Cepheids", "TRGB") or r[3] in DROP:
            continue
        try:
            mu = float(r[4])
        except ValueError:
            continue
        err = float(r[5]) if r[5].strip() else None
        if r[12].strip():
            mu += LMC_MU - float(r[12])
        by[MERGE.get(r[3], r[3])][r[7]].append((mu, err))
    gals = sorted(g for g in by if by[g]["Cepheids"] and by[g]["TRGB"])

    out = []
    for g in gals:
        muC, eC, nC = summarize(by[g]["Cepheids"])
        muT, eT, nT = summarize(by[g]["TRGB"])
        dT = 10 ** (muT / 5 - 5)  # Mpc
        if dT > 10:
            continue
        if g not in cache:
            if offline:
                raise SystemExit(f"{g} not cached")
            cache[g] = {"main": ned_main(g)}
            CACHE.write_text(json.dumps(cache, indent=1, sort_keys=True))
        info = cache[g]["main"]
        MB = info["mag"] - muT if info and info["mag"] else None
        # 3D distances to MW, M31, M33
        p = xyz(info["ra"], info["dec"], muT)
        dist = {"MW": math.dist(p, GC)}  # from the Galactic centre, not the Sun
        for k, a in ANCHORS.items():
            if a:
                dist[k] = math.dist(p, xyz(*a))
        brighter = []
        if dT > 1.5 and info["vel"] is not None:
            for n in RC3:
                if n["vel"] is None or abs(n["vel"] - info["vel"]) > 300 or n["mag"] is None or n["mag"] >= info["mag"]:
                    continue
                sep = ang(info["ra"], info["dec"], n["ra"], n["dec"])  # degrees
                kpc = math.radians(sep) * dT * 1e3
                same = n["name"].replace(" ", "").lower() in {g.replace(" ", "").lower(), info["name"].replace(" ", "").lower()}
                if not same and kpc > 10 and kpc < 300:  # > 10 kpc: not the target itself
                    brighter.append(dict(name=n["name"], kpc=kpc))
        iso = dist["MW"] > 300 and dist["M31"] > 300 and (dist["M33"] > 300 or MB is None or MB < -18) and not brighter
        if MB is not None and MB > -18 and iso:
            grp = "test"
        elif (MB is not None and MB < -20) or dist["MW"] < 50:
            grp = "control"
        else:
            grp = "neither"
        dd = 10 ** ((muC - muT) / 5) - 1
        edd = math.log(10) / 5 * (1 + dd) * math.hypot(eC, eT)
        logm = 9.5 if MB is not None and MB > -15 else 10.0 if MB is not None and MB > -16.5 else 10.5
        pred = prediction(logm) if grp == "test" else (0.0, 0.0)
        out.append(dict(galaxy=g, group=grp, nC=nC, nT=nT, muC=muC, muT=muT, dT_Mpc=dT, MB=MB,
                        dMW=dist["MW"], dM31=dist["M31"], brighter=[f"{n['name']}@{n['kpc']:.0f}" for n in brighter][:3],
                        dd=dd, edd=edd, logMh=logm if grp == "test" else None, pred=pred[0], pred_err=pred[1]))
    CACHE.write_text(json.dumps(cache, indent=1, sort_keys=True))

    print(f"{'galaxy':24s} {'grp':8s} nC nT  d(Mpc)   M_B   dMW  dM31   Δd/d    err   pred")
    for o in out:
        print(f"{o['galaxy']:24s} {o['group']:8s} {o['nC']:2d} {o['nT']:2d} {o['dT_Mpc']:6.2f} "
              f"{o['MB'] if o['MB'] is not None else float('nan'):6.1f} {o['dMW']:5.0f} {o['dM31']:5.0f} "
              f"{o['dd']:+.3f} {o['edd']:.3f} {o['pred']:+.4f}  {','.join(o['brighter'])}")
    groups = {k: [o for o in out if o["group"] == k] for k in ("test", "control")}
    # systematic per galaxy from the control group's reduced chi^2 = 1
    ctl = groups["control"]
    sig = 0.0
    for _ in range(200):
        m, _e = wmean([(o["dd"], math.hypot(o["edd"], sig)) for o in ctl])
        chi = sum((o["dd"] - m) ** 2 / (o["edd"] ** 2 + sig ** 2) for o in ctl) / max(1, len(ctl) - 1)
        if chi <= 1:
            break
        sig += 0.001
    res = {}
    for k, g in groups.items():
        if g:
            res[k] = wmean([(o["dd"], math.hypot(o["edd"], sig)) for o in g])
    print(f"\nsystematic per galaxy (control chi2_red = 1): {sig:.3f}")
    for k, (m, e) in res.items():
        print(f"{k}: N = {len(groups[k])}, mean Δd/d = {m:+.4f} ± {e:.4f}")
    if "test" in res and "control" in res:
        D = res["test"][0] - res["control"][0]
        eD = math.hypot(res["test"][1], res["control"][1])
        t = groups["test"]
        w = [1 / (o["edd"] ** 2 + sig ** 2) for o in t]
        P = sum(o["pred"] * wi for o, wi in zip(t, w)) / sum(w)
        Pe = sum(o["pred_err"] * wi for o, wi in zip(t, w)) / sum(w)
        print(f"Δ = test − control = {D:+.4f} ± {eD:.4f};  benchmark prediction {P:+.4f} ± {Pe:.4f}")
        print(f"  Δ vs 0: {D / eD:+.2f}σ;  Δ vs benchmark: {(D - P) / math.hypot(eD, Pe):+.2f}σ")
        ok = len(t) >= 5 and len(ctl) >= 5
        if not ok:
            verdict = "INCONCLUSIVE (fewer than 5 per group)"
        elif D / eD < -2:
            verdict = "SUPPORTS"
        elif (D - P) / math.hypot(eD, Pe) > 2:
            verdict = "EXCLUDES the benchmark"
        else:
            verdict = "INCONCLUSIVE"
        print(f"verdict: {verdict}")
        # M cap at beta = 0.464: largest grid M whose prediction is within 2 sigma of Δ
        pr = list(csv.DictReader(open(PRED)))
        for mval in sorted({float(r["M_over_Mpl"]) for r in pr}):
            def pm(logm):
                r = [x for x in pr if abs(float(x["M_over_Mpl"]) - mval) < 1e-12 and abs(float(x["logM200"]) - logm) < 1e-9][0]
                return (float(r["dd_bench_n3"]) + float(r["dd_bench_n4"])) / 2
            Pm = sum(pm(o["logMh"]) * wi for o, wi in zip(t, w)) / sum(w)
            print(f"  M = {mval:.1e}: predicted Δ = {Pm:+.4f}, pull {(D - Pm) / eD:+.2f}σ"
                  f"{'  <- excluded at 2σ' if (D - Pm) / eD > 2 else ''}")


if __name__ == "__main__":
    main()
