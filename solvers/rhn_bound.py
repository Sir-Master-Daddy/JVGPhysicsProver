#!/usr/bin/env python3
"""N-N bound states via a scalar 'glue' mediator (Nov 9, 2026).

Question (user, Nov 9): the Z' force between two same-charge RHNs is far
too weak to bind them -- but what if a different particle or force, a
'glue', holds them together? Run the numbers for that.

Setup: two RHNs of mass M_N = 50 MeV interacting through a scalar mediator
of mass m_phi and Yukawa coupling y (scalar exchange is ALWAYS attractive,
unlike vector exchange, which repels like charges). Potential
  V(r) = -alpha * exp(-m_phi r)/r,   alpha = y^2/(4 pi).
The l = 0 radial equation, in units rho = M_N r, eps = E/M_N,
kappa = m_phi/M_N, reduced mass M_N/2, is
  -u''(rho) - alpha exp(-kappa rho)/rho u = eps u,   u(0) = u(R) = 0.
A bound state exists iff the lowest eigenvalue eps_0 < 0. Solved by
finite differences (sparse Hamiltonian, lowest eigenvalue).

Checks built into this script:
  * Coulomb limit (kappa -> 0): eps_0 = -alpha^2/4 exactly (reduced mass
    M_N/2: E_0 = -mu_red alpha^2/2). The solver must reproduce this.
  * Critical coupling at kappa = 1 (m_phi = M_N): the textbook value is
    alpha_crit ~ 1.68 (alpha*M/m_phi ~ 1.68); the solver measures it.
    (The 0.84 sometimes quoted is the critical Debye length in Bohr radii;
    with the reduced mass M/2 the coupling condition is twice that, 1.68.)
  * The Z' itself: for Majorana N's the vector part of the coupling
    vanishes and only the axial part survives; axial exchange is
    spin-dependent and CAN attract in the spin-singlet channel -- so the
    sign is not the obstacle. The obstacle is size: alpha_B = 8.7e-11,
    alpha_B*M_N/m_B = 4.3e-11, ten orders below the critical value.
    (An earlier shorthand, "same charge repels anyway", was the Dirac
    intuition and is corrected here.)

Also computed: the symmetron already in the model (scalar, couples to
mass with g = beta*m_N/M_Pl) and gravity (alpha_G = (M_N/M_Pl)^2,
massless mediator) -- for a (near-)massless mediator the bound state
formally exists but its binding energy must be compared with the
temperature at formation (T ~ 50 MeV): E_bind << T means no bound state
survives. The bound-state mass is M_bound = 2 M_N - E_bind: it does NOT
match 2 M_N, by the binding energy -- the user's "mass need not match"
point, made quantitative.
"""
import numpy as np
from scipy.linalg import eigh_tridiagonal

MN = 0.050            # GeV, RHN mass at the boundary
MPL = 1.22e19         # GeV
BETA = 0.27           # symmetron coupling (MaNGA bound scale)
GB = 3.3e-5
MB = 0.100            # GeV, Z' mass
ALPHA_B = GB ** 2 / (4 * np.pi)
T_FORM = 0.050        # GeV, formation temperature ~ m_B

def eps0(alpha, kappa, R=None, h=0.1):
    """Lowest eigenvalue eps_0 = E_0/M_N of the Yukawa problem.
    Bound state iff eps_0 < 0. Grid spacing h must resolve the state
    (size ~ 2/alpha); R must contain both the state's tail AND the
    potential's range 1/kappa (for small kappa the range is what is big:
    R = max(200, 10/kappa))."""
    if R is None:
        R = max(200.0, 100.0 / max(kappa, 1e-6))
    N = int(R / h)
    rho = (np.arange(1, N) ) * h          # interior points, u(0)=u(R)=0
    V = -alpha * np.exp(-kappa * rho) / rho
    d = 2.0 / h ** 2 + V
    e = -np.ones(N - 2) / h ** 2
    # Lowest eigenvalue only, via the tridiagonal QR/bisection routine:
    # far faster and more reliable than ARPACK near criticality, where
    # the ground state is nearly degenerate with the continuum.
    val = eigh_tridiagonal(d, e, eigvals_only=True, select="i",
                           select_range=(0, 0), check_finite=False)
    return float(np.ravel(val)[0])

def alpha_crit(kappa, lo=0.0, hi=5.0, tol=1e-3):
    """Critical alpha at which eps_0 = 0 (bisection; eps_0 falls with alpha)."""
    if eps0(hi, kappa) > 0:
        return None  # no bound state even at hi; widen if needed
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        if eps0(mid, kappa) < 0:
            hi = mid
        else:
            lo = mid
        if hi - lo < tol:
            break
    return 0.5 * (lo + hi)

if __name__ == "__main__":
    print("=== validation: Coulomb limit eps_0 = -alpha^2/4 ===")
    for alpha in [0.3, 0.5, 1.0]:
        e = eps0(alpha, 1e-3)
        print(f"  alpha={alpha}: eps_0={e:.6f}  exact={-alpha**2/4:.6f}  "
              f"rel. err={abs(e + alpha**2/4)/(alpha**2/4):.2%}")
    print("\n=== critical coupling alpha_crit(kappa), M_N = 50 MeV ===")
    print("  kappa=m_phi/M_N   m_phi      alpha_crit   y_crit=sqrt(4 pi alpha)")
    for kappa in [0.002, 0.02, 0.2, 0.5, 1.0, 2.0]:
        ac = alpha_crit(kappa)
        yc = np.sqrt(4 * np.pi * ac) if ac else float("nan")
        print(f"  {kappa:<16} {kappa*MN*1000:>7.1f} MeV  {ac:>10.4f}   {yc:>8.3f}")
    print("\n=== binding energies above critical (E_bind = |eps_0| * M_N) ===")
    for (y, mphi_MeV) in [(1.0, 1.0), (2.5, 10.0), (5.0, 50.0), (7.0, 100.0),
                          (1.0, 10.0), (0.5, 1.0)]:
        alpha = y * y / (4 * np.pi)
        kappa = (mphi_MeV / 1000.0) / MN
        e = eps0(alpha, kappa)
        if e < 0:
            Eb = -e * MN * 1000  # MeV
            print(f"  y={y}, m_phi={mphi_MeV} MeV: eps_0={e:+.5f}  "
                  f"E_bind={Eb:.3f} MeV  M_bound={2*50 - Eb:.3f} MeV  BOUND")
        else:
            print(f"  y={y}, m_phi={mphi_MeV} MeV: eps_0={e:+.5f}  no bound state")
    print("\n=== what the model already has (no new glue) ===")
    # symmetron: g = beta*m_N/M_Pl, alpha = g^2/(4 pi); mass in vacuum mu
    g_sym = BETA * MN / MPL
    a_sym = g_sym ** 2 / (4 * np.pi)
    mu_eV = 4.31e-29
    mu_GeV = mu_eV * 1e-9
    Eb_sym = (MN * a_sym ** 2 / 4) * 1000  # Coulomb-formula E_bind, MeV
    print(f"  symmetron: alpha={a_sym:.3e}, m_phi={mu_eV:.2e} eV "
          f"(kappa={mu_GeV/MN:.1e}); E_bind~{Eb_sym:.2e} MeV vs T={T_FORM*1000:.0f} MeV")
    print(f"    -> E_bind/T = {Eb_sym/(T_FORM*1000):.2e}: no surviving bound state")
    # gravity: alpha_G = (M_N/M_Pl)^2, massless
    a_G = (MN / MPL) ** 2
    Eb_G = (MN * a_G ** 2 / 4) * 1000
    print(f"  gravity:   alpha_G={a_G:.3e} (massless); E_bind~{Eb_G:.2e} MeV, "
          f"E_bind/T = {Eb_G/(T_FORM*1000):.2e}")
    print(f"    Bohr radius 1/(alpha_G M_N) = {1/(a_G*MN)*0.197e-15:.2e} m")
    # Z' axial channel (spin-singlet attraction possible, but tiny)
    print(f"  Z' axial:  alpha_B={ALPHA_B:.3e}, alpha_B*M_N/m_B={ALPHA_B*MN/MB:.3e} "
          f"vs ~1.68 needed: {ALPHA_B*MN/MB/1.68:.2e} of the way there")
