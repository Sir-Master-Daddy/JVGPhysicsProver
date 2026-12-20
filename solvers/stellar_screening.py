# Stellar screening charge Q for polytropic stars (Sun, K and M dwarfs).
# Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. Licensed under the Apache License, Version 2.0 (see LICENSE).
import numpy as np
from scipy.integrate import solve_ivp
def lane_emden(n):
    def f(x,y): return [y[1], -max(y[0],0)**n - 2*y[1]/x]
    x0=1e-6; ev=lambda x,y: y[0]; ev.terminal=True
    s=solve_ivp(f,[x0,20],[1-x0**2/6,-x0/3],events=ev,dense_output=True,rtol=1e-10,atol=1e-12)
    x1=s.t_events[0][0]; return s, x1
def Q_star(Phi, n):
    k2=6e6*Phi                      # kappa^2 = rho_mean R^2 / M^2
    s,x1=lane_emden(n)
    dth1=s.sol(x1)[1]; rho_ratio_c=-x1/(3*dth1)   # rho_center/rho_mean
    def m2(u):                      # m^2 R^2 at u=r/R
        th=max(s.sol(u*x1)[0],0); return k2*rho_ratio_c*th**n
    def f(u,y): return [y[1], m2(u)*y[0]-2*y[1]/u]
    u0=1e-6; sol=solve_ivp(f,[u0,1],[1,0],rtol=1e-10,atol=1e-14)
    p,dp=sol.y[0,-1],sol.y[1,-1]
    psi_bg=p+dp; C=dp                # exterior psi = psi_bg - C/u  (R=1)
    Cu=psi_bg*k2/3
    return C/Cu, k2
for name,Phi,n in [("Sun (n=3)",2.12e-6,3),("K dwarf 0.7Msun (n=3)",2.12e-6,3),("M dwarf 0.2Msun (n=1.5)",1.93e-6,1.5),("M dwarf 0.5Msun (n=1.5)",2.0e-6,1.5)]:
    Q,k2=Q_star(Phi,n); print(f"{name:26s} kappa^2={k2:6.2f}  Q={Q:.3f}")
# uniform-sphere analytic check
k=np.sqrt(12.7); print("uniform analytic Q(Sun):", 3/k**2*(1-np.tanh(k)/k))
