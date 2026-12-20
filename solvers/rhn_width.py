#!/usr/bin/env python3
"""RHN / Z' decay widths for the B-L benchmark (g_B = 3.3e-5, m_B = 100 MeV).

First-principles partial widths (all in GeV):
  Gamma(Z' -> f fbar) Dirac     = (g^2 m_B / 12 pi) * beta * (1 + 2 mf^2/m_B^2)
  Gamma(Z' -> nu nu) Majorana   = (1/2) * (g^2 m_B / 12 pi) per flavor (massless)
  Gamma(Z' -> N N) Majorana     = (1/2) * (g^2 m_B / 12 pi) * (1 - 4 M_N^2/m_B^2)^{3/2}
                                   per flavor, 0 if M_N >= m_B/2
  Gamma(N -> ...) seesaw-mixed  = G_F^2 M_N^5 |U|^2 / (192 pi^3) per channel,
                                   |U|^2 = m_nu / M_N (seesaw), m_nu = 0.05 eV.
                                   C = channel count (1 = single channel, 10 = full).

Outputs: Br_inv(M_N) table, the Dirac-neutrino sensitivity, the RHN lifetime
vs M_N, and the electron phase-space correction justifying the massless-e
approximation used in the Lean width module.
"""
import math

g = 3.3e-5
mB = 0.100          # GeV
GF = 1.1663787e-5   # GeV^-2
me = 0.511e-3       # GeV
mnu = 0.05e-9       # GeV (0.05 eV)
hbar = 6.582119569e-25  # GeV s

U = g**2 * mB / (12 * math.pi)   # width unit: one Dirac fermion pair, massless
print(f"width unit U = g^2 m_B / 12pi = {U:.4e} GeV")

def beta(mf):
    return math.sqrt(max(0.0, 1 - 4 * mf**2 / mB**2))

gee = U * beta(me) * (1 + 2 * me**2 / mB**2)
print(f"Gamma(Z'->ee)   = {gee:.4e} GeV  (massless limit {U:.4e}; rel. corr. {gee/U-1:+.2e})")
gnunu = 3 * U / 2
print(f"Gamma(Z'->nunu) Majorana, 3 flavors = {gnunu:.4e} GeV  (= 1.5 U)")

def ps_nn(MN):
    """Majorana NN phase space (1 - 4 M_N^2/m_B^2)^{3/2}, 0 above threshold."""
    x = 1 - 4 * MN**2 / mB**2
    return x**1.5 if x > 0 else 0.0

def brinv(MN, dirac_nu=False):
    gnu = 3 * U if dirac_nu else 3 * U / 2
    gnn = 3 * U / 2 * ps_nn(MN)
    return (gnu + gnn) / (gnu + gnn + gee)

print("\nBr_inv(M_N) — Majorana active neutrinos (library convention):")
for MN_MeV in [0, 10, 25, 40, 45, 49, 50, 60, 100]:
    print(f"  M_N = {MN_MeV:5.0f} MeV: PS = {ps_nn(MN_MeV*1e-3):.4f}  Br_inv = {brinv(MN_MeV*1e-3):.4f}")
print("\nBr_inv(M_N) — Dirac active neutrinos (sensitivity check):")
for MN_MeV in [0, 50]:
    print(f"  M_N = {MN_MeV:5.0f} MeV: Br_inv = {brinv(MN_MeV*1e-3, dirac_nu=True):.4f}")

print("\nNA64 epsilon threshold 3.3e-5*sqrt(Br)/0.3028:")
for label, Br in [("library heavy (0.60)", 0.60), ("library unbroken (0.75)", 0.75),
                  ("Dirac light (0.818)", brinv(0, True)), ("Dirac heavy (0.75)", brinv(0.05, True))]:
    print(f"  {label}: {3.3e-5*math.sqrt(Br)/0.3028:.4e}  (eps-route margin vs 2.09e-4: {2.09e-4/(3.3e-5*math.sqrt(Br)/0.3028):.2f}x)")

print("\nRHN lifetime tau = hbar / Gamma, Gamma = G_F^2 M_N^4 m_nu / (192 pi^3) * C:")
def tau(MN_GeV, C=1):
    Gamma = GF**2 * MN_GeV**4 * mnu / (192 * math.pi**3) * C
    return hbar / Gamma
for MN in [0.05, 0.1, 0.5, 0.87, 1.0, 2.0, 6.0]:
    print(f"  M_N = {MN:5.2f} GeV: tau(C=1) = {tau(MN,1):.3e} s   tau(C=10) = {tau(MN,10):.3e} s")
# threshold where tau = 1 s
for C in [1, 10]:
    MN_thr = (hbar * 192 * math.pi**3 / (GF**2 * mnu * C)) ** 0.25
    print(f"  tau = 1 s at M_N = {MN_thr:.3f} GeV (C={C})")
print(f"\nBoltzmann factor at BBN (T = 1 MeV) for M_N = 50 MeV: exp(-50) = {math.exp(-50):.2e}")
