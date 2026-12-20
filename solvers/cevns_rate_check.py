#!/usr/bin/env python3
"""Does the paper's CEvNS number match what a stopped-pion experiment measures? (Dec 2, 2026)

The paper quotes delta sigma / sigma_SM at one momentum transfer, q = 50 MeV (CEvNSPort), and the
recoil tilt at fixed nuclear recoil T (TiltPort). COHERENT counts events: the SM rate summed over the
SNS flux (prompt nu_mu at 29.8 MeV; delayed nu_e and nu_mu-bar Michel spectra, equal numbers) and
over recoil energies above a threshold. This script computes that event-weighted shift.

Model: amplitude ratio x(q) = sqrt2 g^2 (N+Z) / (G_F Q_W (m^2 + q^2)), Q_W = N - (1 - 4 s2w) Z
(B-L: nucleon charge 1, neutrino charge -1; same sign as the SM vector charge -Q_W/2, so the
interference is constructive). dsigma/dT scales as (1 + x)^2, exactly, at tree level.
SM shape: dsigma/dT ~ Q_W^2 F^2(q) (1 - M T / (2 E^2) - T / E), Helm form factor. The ratio is
insensitive to the form factor and the flux normalization, which cancel to first order.

Reports: the fixed-q value the paper uses, the exact (1+x)^2 - 1 at that q, and the event-weighted
shift for CsI and Ge above several recoil thresholds, and for the sin^2 theta_W range [0.2312, 0.2386].

Dec 3, 2026: this is a quick Riemann sum (600 recoil x 4000 energy points); it reads about 0.01-0.02
points high. The paper's event rates are now proved in Lean (Theories/CEvNSRate.lean,
CEvNSRateBins.lean) from the SM bin weights of solvers/cevns_bins.py, which integrates accurately.

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import math

import numpy as np

G_F = 1.1663788e-5      # GeV^-2
AMU = 0.9314941         # GeV
M_MU, M_PI = 0.1056584, 0.1395704
E_PROMPT = (M_PI ** 2 - M_MU ** 2) / (2 * M_PI)
G_B, M_B = 3.3e-5, 0.100
NUCLEI = {"Cs": (78, 55, 132.905), "I": (74, 53, 126.904), "Ge72": (40, 32, 71.92), "Ge74": (42, 32, 73.92)}


def x_amp(N, Z, q2, s2w):
    qw = N - (1 - 4 * s2w) * Z
    return math.sqrt(2) * G_B ** 2 * (N + Z) / (G_F * qw * (M_B ** 2 + q2))


def helm(q, A):
    """Helm form factor, q in GeV, standard Lewin-Smith parameters."""
    if q == 0:
        return 1.0
    hbarc = 0.1973269804  # GeV fm
    c = 1.23 * A ** (1 / 3) - 0.60
    a, s = 0.52, 0.9
    rn = math.sqrt(c * c + 7 / 3 * math.pi ** 2 * a * a - 5 * s * s)
    qr = q * rn / hbarc
    j1 = (math.sin(qr) - qr * math.cos(qr)) / qr ** 2
    return 3 * j1 / qr * math.exp(-(q * s / hbarc) ** 2 / 2)


def flux_grid():
    """SNS spectrum per POT up to a common factor: list of (E, weight)."""
    E = np.linspace(1e-4, M_MU / 2, 4000)
    dE = E[1] - E[0]
    y = E / M_MU
    nue = 192 / M_MU * y ** 2 * (0.5 - y)
    numub = 64 / M_MU * y ** 2 * (0.75 - y)
    pts = [(E_PROMPT, 1.0)]
    pts += [(e, w * dE) for e, w in zip(E, nue + numub)]
    return pts


def rate_shift(nuc_list, T_lo_keV, s2w, T_hi_keV=200.0):
    """Event-weighted fractional shift above T_lo, summed over nuclei in the target."""
    flux = flux_grid()
    sm = bsm = 0.0
    for name in nuc_list:
        N, Z, A_amu = NUCLEI[name]
        M = A_amu * AMU
        qw = N - (1 - 4 * s2w) * Z
        for T in np.linspace(T_lo_keV, T_hi_keV, 600) * 1e-6:
            q2 = 2 * M * T
            f2 = helm(math.sqrt(q2), A_amu) ** 2
            kin = 0.0
            for E, w in flux:
                k = 1 - M * T / (2 * E * E) - T / E
                if k > 0:
                    kin += w * k
            base = M * qw ** 2 * f2 * kin
            sm += base
            bsm += base * (1 + x_amp(N, Z, q2, s2w)) ** 2
    return bsm / sm - 1


def main():
    s2w0 = 0.2312
    N, Z = 78, 55
    q2 = 0.050 ** 2
    lin = 2 * x_amp(N, Z, q2, s2w0)
    exact = (1 + x_amp(N, Z, q2, s2w0)) ** 2 - 1
    M = 132.905 * AMU
    print(f"Cs at q = 50 MeV (T = {q2 / (2 * M) * 1e6:.1f} keV): paper (linear 2x) = {100 * lin:.3f}%, "
          f"exact (1+x)^2-1 = {100 * exact:.3f}%")
    print(f"prompt nu_mu energy {1e3 * E_PROMPT:.2f} MeV")
    for target, nl in (("CsI", ["Cs", "I"]), ("Ge (nat-like 72/74)", ["Ge72", "Ge74"])):
        for s2w in (0.2312, 0.2386):
            row = ", ".join(f"T>{t:g} keV: {100 * rate_shift(nl, t, s2w):.2f}%" for t in (3, 5, 8, 12, 20))
            print(f"{target:20s} s2w={s2w}: {row}")
    # reactor limit (q -> 0) for Ge, the contact value
    for s2w in (0.2312, 0.2386):
        print(f"Ge74 q->0 (reactor), s2w={s2w}: {100 * ((1 + x_amp(42, 32, 0.0, s2w)) ** 2 - 1):.2f}%")


if __name__ == "__main__":
    main()
