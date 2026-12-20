# Symmetron profile in a Milky-Way-like halo: F(r) = a_phi/a_N at beta = 1.
# Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. Licensed under the Apache License, Version 2.0 (see LICENSE).
import numpy as np
from scipy.integrate import solve_bvp, quad
h=0.674; rhocrit=2.775e11*h**2/1e9      # Msun/kpc^3
rho_c=300*rhocrit
mu=1/148.37                              # 1/kpc
M200=1e12; c=12
R200=(3*M200/(4*np.pi*200*rhocrit))**(1/3); rs=R200/c
rhos=M200/(4*np.pi*rs**3*(np.log(1+c)-c/(1+c)))
Mb=1e10; ab=0.7
def rho(r): return rhos/((r/rs)*(1+r/rs)**2) + Mb*ab/(2*np.pi*r*(r+ab)**3)
def Menc(r):
    x=r/rs; return 4*np.pi*rhos*rs**3*(np.log(1+x)-x/(1+x)) + Mb*r**2/(r+ab)**2
def f(r,y):
    psi,dp=y
    return np.vstack([dp, -2/r*dp + mu**2*((rho(r)/rho_c-1)*psi+psi**3)])
def bc(ya,yb): return np.array([ya[1], yb[0]-1])
r=np.concatenate([np.logspace(-2,np.log10(3000),4000)])
guess=np.vstack([0.5*(1+np.tanh((r-60)/40)), np.gradient(0.5*(1+np.tanh((r-60)/40)),r)])
sol=solve_bvp(f,bc,r,guess,tol=1e-6,max_nodes=200000)
print("converged:",sol.status, sol.message)
GMc2=4.7857e-17 # kpc per Msun
def ratio(R):
    p,dp=sol.sol(R); return 1e-6*p*dp*R**2/(GMc2*Menc(R)), p
for R in [4,8,20,50,80,100,150]:
    q,p=ratio(R); print(f"r={R:4d} kpc  psi={p:.4f}  a_phi/a_N(beta=1)={q:.4f}")
from scipy.optimize import brentq
print("half-VEV radius:", brentq(lambda R: sol.sol(R)[0]-0.5, 1, 500))
print("rho=rho_c crossing:", brentq(lambda R: rho(R)-rho_c, 10, 500))
