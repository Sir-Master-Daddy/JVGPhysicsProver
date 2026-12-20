# Translate the MaNGA gas–star bound (ΔG/G < 0.1) into a symmetron β bound per halo mass.
# Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. Licensed under the Apache License, Version 2.0 (see LICENSE).
import numpy as np
from scipy.integrate import solve_bvp
h=0.674; rhocrit=2.775e11*h**2/1e9; rho_c=300*rhocrit; mu=1/148.37; GMc2=4.7857e-17
def solve(M200,c,Mb,ab):
    R200=(3*M200/(4*np.pi*200*rhocrit))**(1/3); rs=R200/c
    rhos=M200/(4*np.pi*rs**3*(np.log(1+c)-c/(1+c)))
    rho=lambda r: rhos/((r/rs)*(1+r/rs)**2)+(Mb*ab/(2*np.pi*r*(r+ab)**3) if Mb else 0)
    Menc=lambda r: 4*np.pi*rhos*rs**3*(np.log(1+r/rs)-(r/rs)/(1+r/rs))+(Mb*r**2/(r+ab)**2 if Mb else 0)
    f=lambda r,y: np.vstack([y[1],-2/r*y[1]+mu**2*((rho(r)/rho_c-1)*y[0]+y[0]**3)])
    bc=lambda a,b: np.array([a[1],b[0]-1])
    r=np.logspace(-2,np.log10(3000),4000); g=0.5*(1+np.tanh((r-60)/40))
    s=solve_bvp(f,bc,r,np.vstack([g,np.gradient(g,r)]),tol=1e-6,max_nodes=300000)
    F=lambda R: 1e-6*s.sol(R)[0]*s.sol(R)[1]*R**2/(GMc2*Menc(R))
    return s.status,F,R200
Q=0.12
for lab,M,c,Mb,ab in [("MW-like 1e12",1e12,12,1e10,0.7),("1e11 (c=14)",1e11,14,1e9,0.5),("1e10 dwarf (c=17)",1e10,17,0,0)]:
    st,F,R200=solve(M,c,Mb,ab)
    row=[]
    for R in [2,5,10]:
        Fr=F(R); b=np.sqrt(0.1/((1-Q)*Fr)) if Fr>0 else np.inf
        row.append(f"r={R}kpc F={Fr:.4f} -> beta<{b:.2f}")
    print(f"{lab:18s} R200={R200:.0f}kpc ok={st==0} | "+" | ".join(row))
