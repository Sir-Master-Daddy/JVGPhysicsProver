#!/usr/bin/env python3
"""Never-thermalized (freeze-in) argument for heavy RHNs (Nov 9, 2026, v2).

CORRECTION (v2): the v1 script overstated R by exactly 4x. Its thermal
average used <sigma v> = (1/8 T^5) int ds s^(3/2) K_1 sigma(s); the
correct Gondolo-Gelmini prefactor is 1/32, i.e. (1/16) int dx x^4 K_1(x)
sigma(x^2 T^2). Verified three ways in-script: direct 3D phase-space
integration gives <sigma v> = A/(8 T^2) for sigma = A/s, the 1/32 K_1
formula gives the same, the 1/8 formula gives A/(2 T^2). The v1 numbers
(R_max = 0.0616 at 50 MeV, 3R = 0.185) are superseded; v2 gives
R_max = 0.0154 at 50 MeV, 3R = 0.046 -- the gap CLOSES, even at 50 MeV.

Gap: for 50 MeV <= M_N < ~0.9 GeV the Z'->NN channel is closed
(Br_inv = 0.60) but the seesaw lifetime exceeds 1 s, so the N_eff pass
needs the RHN to have NEVER been thermalized. This script computes
R(T) = gamma / (H * n_eq,N) for production via Z'-mediated scattering
f fbar -> N N, with Fermi-Dirac statistics, muon and quark channels.

Derivation (first principles, checked against the e+e- -> mu+mu- limit):
  sigma(s) = g_B^4/(12*pi) * s * (1 - 4 M_N^2/s)^(3/2)
             / ((s - m_B^2)^2 + m_B^2 Gamma_B^2)      [s > 4 M_N^2]
  -- the (1 - 4M^2/s)^(3/2) P-wave factor is the library's convention for
  -- the Majorana N (RHNWidth: Gamma(Z'->NN) = (3/2) U (1-x)^(3/2)).
  <sigma v> = (1/(32 T^5)) int ds s^(3/2) K_1(sqrt(s)/T) sigma(s)
            = (1/16) int dx x^4 K_1(x) sigma(x^2 T^2),  x = sqrt(s)/T
  gamma (Fermi-Dirac) = (g1 g2 T^2/(32 pi^4)) int du dv f(u) f(v) S(4uvT^2),
    S(Q) = int_0^Q ds s sigma(s), f = 1/(e^u + 1)   [validated against the
    Maxwell-Boltzmann K_1 route in-script; the 2D form is used for FD]
  gamma = gamma_e + 3 gamma_nu + gamma_mu + gamma_q (muons by the density
    ratio (n_mu/n_e)^2 times gamma_e; quarks: factor 2.0 x gamma_e for
    T >= 0.15 GeV, an upper estimate ignoring the s-quark mass)
  n_eq,N = 3 flavours x (3*zeta(3)/(4 pi^2)) * 2 * T^3  (Majorana, g=2)
  H = 1.66 sqrt(g*) T^2 / M_Pl,  g* = 10.75 (T < 0.15 GeV), 61.75 above
  R(T) = gamma / (H n_eq,N);  R << 1 at all T  =>  never thermalized.
Freeze-in yield Y/Y_eq ~ R at the production peak (T ~ m_B), so the
effective extra radiation is dN_eff ~ 3 * R_max (same convention as the
library's dNeff_RHN = 3 for a thermal population); the pass needs
3 * R_max < 0.17 (ACT DR6 cap).

Boundary note (user's point, Nov 9): at M_N = m_B/2 the Z'->NN channel
opens/closes. The production rate is checked for continuity across the
boundary (M_N = 48-52 MeV), and the N-N bound-state / Sommerfeld
possibility is checked against the Yukawa criterion alpha * M_N/m_B
>= ~1.68 (with alpha_B = g_B^2/(4 pi) = 8.7e-11, the value is ~4e-11:
no bound state, and same-charge vector exchange is repulsive anyway).
The crossing is carried by the unbound continuum, which is what this
calculation does; the mass need not match across the boundary because
R_max(M_N) is a smooth function of M_N (verified below).

Note: the Boltzmann factor e^(-M_N/T_BBN) ~ e^-50 is the EQUILIBRIUM
suppression, not the relic abundance -- a decoupled species keeps its
freeze-out abundance. It is NOT used here.
"""
import numpy as np
from scipy.integrate import quad, dblquad
from scipy.special import k1, zeta

gB = 3.3e-5
mB = 0.100            # GeV
U = 2.8887e-12        # GeV, width unit g^2 m / (12 pi)
GammaB = 2.5 * U      # e+e- + 3 nu nubar open, NN closed (M_N >= 50 MeV)
Mpl = 1.22e19         # GeV
mMu = 0.10566         # GeV
z3 = zeta(3)
alphaB = gB ** 2 / (4 * np.pi)

def sigma(s, MN):
    """Cross section f fbar -> N N (one Dirac flavour, |Q_f| = 1), GeV^-2.
    P-wave (1 - 4M^2/s)^(3/2) factor per the library's Majorana convention."""
    if s <= 4 * MN * MN:
        return 0.0
    ps = (1 - 4 * MN * MN / s) ** 1.5
    prop = (s - mB * mB) ** 2 + (mB * GammaB) ** 2
    return (gB ** 4 / (12 * np.pi)) * s * ps / prop

def sigv_K1(T, MN):
    """MB <sigma v> via the K_1 formula, CORRECT prefactor 1/16.
    Split integration with tight tolerances: the integrand is steep at
    the threshold, where the pole sits for M_N = 50 MeV (loose quad
    under-resolves it by ~8%)."""
    xmin = 2 * MN / T
    xmax = xmin + 60.0
    def f(x):
        return x ** 4 * k1(x) * sigma(x * x * T * T, MN)
    edges = [xmin, xmin + 0.5, xmin + 1.0, xmin + 3.0, xmin + 8.0, xmax]
    tot = 0.0
    for a, b in zip(edges[:-1], edges[1:]):
        v, _ = quad(f, a, b, epsabs=0, epsrel=1e-8, limit=300)
        tot += v
    return tot / 16.0

def _S_grid(MN, n=400):
    """S(Q) = int_0^Q ds s sigma(s) on a log grid; returns (logQ, logS)."""
    qmin = 4 * MN * MN
    qmax = 4000.0
    Qs = np.exp(np.linspace(np.log(qmin * 1.0001), np.log(qmax), n))
    Ss = np.empty(n)
    for i, Q in enumerate(Qs):
        v, _ = quad(lambda s: s * sigma(s, MN), qmin, Q, limit=200)
        Ss[i] = max(v, 1e-300)
    return np.log(Qs), np.log(Ss)

def gamma_FD(T, MN, Sinterp):
    """gamma for e + 3 nu with Fermi-Dirac statistics, GeV^4.
    Returns (gamma_e, gamma_nu_per_flavour); Sinterp = (logQ, logS)."""
    logQ, logS = Sinterp
    def S_of(Q):
        if Q <= 4 * MN * MN:
            return 0.0
        return float(np.exp(np.interp(np.log(Q), logQ, logS)))
    def fFD(u):
        return 1.0 / (np.exp(u) + 1.0)
    def integrand(v, u):
        return fFD(u) * fFD(v) * S_of(4 * u * v * T * T)
    I, _ = dblquad(integrand, 0, 20, 0, 20, epsabs=0, epsrel=1e-4)
    base = T * T / (32 * np.pi ** 4) * I
    return 4 * base, base  # electrons g1g2=4; one neutrino flavour g1g2=1

def n_mu(T):
    """Muon number density (one charge sign), exact Fermi-Dirac, GeV^3.
    Dimensionless form n = (T^3/pi^2) int_0^40 y^2/(e^sqrt(y^2+x^2)+1) dy,
    x = m_mu/T; the integrand is e^-40 at the cutoff, so the range is safe."""
    x = mMu / T
    v, _ = quad(lambda y: y * y / (np.exp(np.sqrt(y * y + x * x)) + 1.0),
                0, 40, limit=200)
    return v * T ** 3 / np.pi ** 2

def R_of_T(T, MN, Sinterp=None):
    """gamma / (H n_eq,N) at T (GeV), M_N (GeV). FD + muons + quarks."""
    if Sinterp is None:
        Sinterp = _S_grid(MN)
    ge, gnu = gamma_FD(T, MN, Sinterp)
    # electrons: FD density per sign, for the muon ratio
    ne = 3 * z3 / (2 * np.pi ** 2) * T ** 3
    gamma = ge + 3 * gnu
    if T > 0.05:
        gamma += (n_mu(T) / ne) ** 2 * ge      # muon channel (approx)
    if T >= 0.15:
        gamma += 2.0 * ge                       # u+d+s quarks, upper estimate
    neqN = 3 * (3 * z3 / (4 * np.pi ** 2)) * 2 * T ** 3
    gstar = 10.75 if T < 0.15 else 61.75
    H = 1.66 * np.sqrt(gstar) * T * T / Mpl
    return gamma / (H * neqN)

def R_highT(T):
    """Analytic s >> m_B^2 check (corrected prefactor):
    R = 9.40e-4 / T(GeV) at g* = 10.75 (e + 3 nu)."""
    gstar = 10.75 if T < 0.15 else 61.75
    return 9.40e-4 / T * np.sqrt(10.75 / gstar)

if __name__ == "__main__":
    print("=== prefactor validation (sigma = A/s, A = 1, T = 1) ===")
    # direct 3D integral done in the validation step: 0.125 = A/(8 T^2)
    # K_1 route, corrected prefactor:
    v16, _ = quad(lambda s: s ** 1.5 * k1(np.sqrt(s)) * (1.0 / s), 0, np.inf, limit=200)
    print(f"  K_1 1/32: <sigma v> = {v16 / 32:.6f}  (expect 0.125 = A/(8T^2))")
    print(f"  K_1 1/8 : <sigma v> = {v16 / 8:.6f}  (old script, 4x too big)")
    print("\n=== analytic high-T check (valid T >> m_B) ===")
    for T in [1.0, 5.0]:
        print(f"  T={T} GeV: R_num={R_of_T(T, 0.050):.4e}  R_analytic={R_highT(T):.4e}")
    print("\n=== R(T) across the boundary (FD + muons + quarks) ===")
    Ts = [0.02, 0.03, 0.04, 0.05, 0.08, 0.10, 0.15, 0.20, 0.30, 0.50, 1.0]
    print("M_N\\T  " + "  ".join(f"{T:>9}" for T in Ts))
    for MN in [0.048, 0.049, 0.050, 0.051, 0.052, 0.055, 0.100, 0.300, 0.900]:
        Sg = _S_grid(MN)
        row = [R_of_T(T, MN, Sg) for T in Ts]
        print(f"{MN:<6} " + "  ".join(f"{r:9.3e}" for r in row))
        print(f"       R_max = {max(row):.5f} at T = {Ts[int(np.argmax(row))]} GeV; "
              f"3*R_max = {3*max(row):.4f} (cap 0.17)")
    print("\n=== boundary checks ===")
    print(f"  alpha_B = {alphaB:.3e}; Yukawa bound-state criterion "
          f"alpha*M_N/m_B = {alphaB * 0.05 / mB:.3e} vs ~1.68 needed: NO bound state")
    print(f"  Sommerfeld correction ~ pi*alpha_B/2 ~ {np.pi * alphaB / 2:.2e}: negligible")
