# Early-structure (JWST) growth with a density-triggered symmetron: constant-G vs proper SSB.
# Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. Licensed under the Apache License, Version 2.0 (see LICENSE).
#
# Oct 29 2026: β grid now evaluated at the MaNGA gas–star bounds (β < 0.271 dwarf,
# β < 0.421 1e11 Msun halo; Lean: Benchmark6FM.beta_bound_dwarf_value,
# LegacyPort.manga_1e11_beta). The old 0.76 solar wide-binary cap is DEAD
# (stars are screened: Benchmark6FM.wide_binaries_toothless) and kept only as
# a labelled comparison column.
# Nov 20 2026: paper bound is now β < 0.489 (MaNGA sample floor, 2e11 halo,
# 5 kpc reading: MaNGASample.manga_2e11_beta_5kpc); 0.271 and 0.421 are kept
# as below-floor extrapolations. At 0.489: instant 1.016/1.060/1.106,
# gradual 1.001/1.011/1.028 (z = 8/7/6).
# Nov 22 2026: Cassini-safe benchmark M = 5e-4 Mpl (CassiniWindow.lean). rho_c is
# unchanged, so z_SSB = 8.84 is unchanged; the Compton length halves to 74.185 kpc
# and the bound is beta < 0.465 (Cassini). Default is now that benchmark; pass
# --v3 for the old M = 1e-3 (148.37 kpc) run.
import sys
import numpy as np
from scipy.integrate import solve_ivp, quad
# Planck 2018
h=0.674; Om=0.315; Ob=0.0493; ns=0.965; s8=0.811; OL=1-Om
rho_m0 = Om*2.775e11*h**2       # Msun/Mpc^3
COMPTON_MPC = 0.14837 if "--v3" in sys.argv else 0.074185   # Compton length, Mpc
mu_phys = 1/COMPTON_MPC           # Mpc^-1
print("Compton length = %.3f kpc" % (1000*COMPTON_MPC))
aSSB = (Om/300)**(1/3)          # rho_m(a)=300 rho_crit0
print("z_SSB =", 1/aSSB-1)
def EH(k):  # Eisenstein-Hu no-wiggle, k in 1/Mpc
    Omh2=Om*h*h; fb=Ob/Om; T=2.7255/2.7
    s=44.5*np.log(9.83/Omh2)/np.sqrt(1+10*(Ob*h*h)**0.75)
    aG=1-0.328*np.log(431*Omh2)*fb+0.38*np.log(22.3*Omh2)*fb**2
    G=Om*h*(aG+(1-aG)/(1+(0.43*k*s)**4))
    q=k*T**2/(Omh2)
    q=q*Om*h/G
    L=np.log(2*np.e+1.8*q); C=14.2+731/(1+62.5*q)
    return L/(L+C*q*q)
def W(x): return 3*(np.sin(x)-x*np.cos(x))/x**3
def sig2(R,norm=1):
    f=lambda lk: (np.exp(lk))**(3+ns)*EH(np.exp(lk))**2*W(np.exp(lk)*R)**2
    return norm*quad(f,np.log(1e-4),np.log(1e3),limit=400)[0]/(2*np.pi**2)
R8=8/h; A=s8**2/sig2(R8)
def E2(a): return Om/a**3+OL
def growth(k, beta, mode, a0=1e-3, a1=1.0):
    def rhs(lna,y):
        a=np.exp(lna); d,dp=y
        Oma=Om/a**3/E2(a); dlnH=-1.5*Om/a**3/E2(a)
        if mode=='const': geff=1+2*beta**2
        elif mode=='instant':       # full coupling switched on instantly at z_SSB, no Yukawa
            geff=1 if a<=aSSB else 1+2*beta**2
        elif mode=='ssb':
            if a<=aSSB: geff=1
            else:
                fac=1-(aSSB/a)**3
                m=np.sqrt(2)*mu_phys*np.sqrt(fac)*a   # comoving eff. mass
                geff=1+2*beta**2*fac*k*k/(k*k+m*m)
        else: geff=1
        return [dp, -(2+dlnH)*dp+1.5*Oma*geff*d]
    sol=solve_ivp(rhs,[np.log(a0),np.log(a1)],[a0,a0],dense_output=True,rtol=1e-9,atol=1e-14)
    return sol
def D(sol,a): return sol.sol(np.log(a))[0]
def fST(nu):
    A_,q,p=0.3222,0.707,0.3
    return A_*np.sqrt(2*q/np.pi)*nu*(1+(q*nu*nu)**-p)*np.exp(-q*nu*nu/2)
M=1e10; R=(3*M/(4*np.pi*rho_m0))**(1/3); k=1/R
s0=np.sqrt(A*sig2(R))
print("R_L=%.3f Mpc, sigma(M,z=0)=%.3f"%(R,s0))
ref=growth(k,0,'lcdm')
def boost(beta,z,mode):
    a=1/(1+z); mod=growth(k,beta,mode)
    r=D(mod,a)/D(ref,a)
    sig=s0*D(ref,a)/D(ref,1.0)
    nu=1.686/sig
    return r, fST(nu/r)/fST(nu)
BETAS=[0.465] if "--v3" not in sys.argv else [0.271, 0.421, 0.489, 0.76]   # MaNGA dwarf (extrapolation), MaNGA 1e11 (extrapolation), MaNGA sample floor 2e11 @ 5 kpc (paper bound), DEAD wide-binary cap (comparison only)
print("\nPAPER §IV TABLE (1e10 Msun halos):")
for mode,lab in [('instant','instant switch-on at z_SSB (upper bound)'),('ssb','gradual beta(a) + Yukawa')]:
    for b in BETAS:
        row=[f"{boost(b,z,mode)[1]:.4f}" for z in [9,8,7,6]]
        print(f" {lab:42s} beta={b}: z=9/8/7/6 ->", row)
