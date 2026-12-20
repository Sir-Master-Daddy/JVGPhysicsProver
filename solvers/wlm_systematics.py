#!/usr/bin/env python3
"""WLM gas-star difference D: how much rests on the stellar anisotropy assumption.

Information only (PATTERNS.md, test 1, after Result v0). It changes no score.

Leaman et al. 2012 (arXiv:1202.4474) correct the stellar rotation for
asymmetric drift with the reduced equation
    vc^2 = vphi^2 + sigphi^2 (2R/Rd - 1),
which assumes sigphi^2/sigR^2 = alpha = 0.5, an exponential density profile
(Rd = 3.45 arcmin at 985 kpc) and a flat sigma_R. Their quoted masses give
vc_star and vc_gas (M = vc^2 R / G); the HI curve is not corrected for drift.

The general form with flat sigma_R and an exponential disc, neglecting the
sigma_z term, is
    vc^2 = vphi^2 + sigR^2 (R/Rd - (1 - alpha)).
The script back-solves Leaman's correction term at alpha = 0.5, then re-reads it
at alpha = 0.7 and 1.0 (isotropic, plausible for WLM's thick, q0 = 0.4-0.6 stellar
body) in two ways: (i) the measured dispersion is sigphi, (ii) it is sigR.
vphi (not tabulated in the paper) is bracketed at 10-17 km/s.

Usage: python3 solvers/wlm_systematics.py

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import math

G = 4.30091e-6                                  # kpc (km/s)^2 / Msun
RD = 3.45 / 60 * math.pi / 180 * 985            # kpc
# radius (kpc), stellar dynamical mass, HI-derived mass (Leaman+2012 Sec. V.1)
POINTS = [(1.656, 4.3e8, 3e8), (2.865, 8.5e8, 7e8)]
PRED = {1.656: 0.18, 2.865: 0.20}               # benchmark D, PATTERNS.md Result v0
GAS_AD = 2 / 49                                 # HI drift correction, V/sigma ~ 7: +~4% in vc^2


def d_value(vg2, vs2):
    return (vg2 - vs2) / vs2


def rule_corrected():
    """The pre-registered rule's standard correction applied to the gas side (PATTERNS Amendment 4):
    v_c^2 = v_rot^2 + sigma^2 (2r/R_d - 1), sigma/v = 1/7 (Leaman: gas V/sigma ~ 7), R_d as above."""
    for R, ms, mg in POINTS:
        vs2, vg2 = G * ms / R, G * mg / R
        vg2c = vg2 * (1 + (2 * R / RD - 1) / 49)
        print(f"rule-corrected gas: R = {R} kpc: D = {d_value(vg2, vs2):+.3f} -> {d_value(vg2c, vs2):+.3f}")


def main():
    print(f"Rd = {RD:.3f} kpc")
    for r, ms, mg in POINTS:
        vs2, vg2 = G * ms / r, G * mg / r
        x = r / RD
        print(f"\nR = {r} kpc: vc_star {vs2 ** .5:.1f}, vc_gas {vg2 ** .5:.1f} km/s, "
              f"D (as published) {d_value(vg2, vs2):+.2f}, predicted {PRED[r]:+.2f}")
        lo, hi = 1e9, -1e9
        for vphi in (10, 13, 17):
            corr = vs2 - vphi ** 2
            sphi2 = corr / (2 * x - 1)
            cells = []
            for a in (0.5, 0.7, 1.0):
                d1 = d_value(vg2, vphi ** 2 + sphi2 / a * (x - (1 - a)))
                d2 = d_value(vg2, vphi ** 2 + 2 * sphi2 * (x - (1 - a)))
                lo, hi = min(lo, d1, d2), max(hi, d1, d2)
                cells.append(f"a={a}: {d1:+.2f} / {d2:+.2f}")
            print(f"  vphi {vphi:2d}: drift term = {corr / vs2:.0%} of vc^2 | " + "  ".join(cells))
        print(f"  D range over the assumptions: {lo:+.2f} .. {hi:+.2f}; "
              f"gas drift correction adds about {GAS_AD:+.2f}")


if __name__ == "__main__":
    main()
    rule_corrected()
