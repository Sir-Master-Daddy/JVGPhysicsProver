#!/usr/bin/env python3
"""Section IV re-run at beta = 0.27-0.42 (Record 7, action 2; Nov 9, 2026).

The paper's Section IV table is the CONSTANT-G approximation at z=10
(beta = 0.10/0.20/0.33/0.50/0.76 -> boost 1.12x/1.56x/3.06x/9.22x/49.0x),
and the beta <= 0.35 bound drawn from it FELL on Oct 28 (it rested solely on
the JWST factor plus that constant-coupling table). The proper symmetron
switches on only at z_SSB = 8.84, so at z=10 the boost is 1.000 at every beta.

This script re-runs the PROPER symmetron (beta(a), Yukawa) at the couplings
that now matter -- beta = 0.27 (MaNGA bound) and beta = 0.42 (1e11-halo cap)
-- plus beta = 0.20/0.35 for reference, and the constant-G check at the new
couplings for comparison. Prints the growth ratio r = D/D_LCDM and the
Sheth-Tormen abundance boost B for 1e10 Msun halos.
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import early_structure_ssb as s

betas = [0.20, 0.27, 0.35, 0.42, 0.50]
print("PROPER symmetron: D ratio r and ST boost B")
print(f"{'z':>4} " + " ".join(f"beta={b:<5}" for b in betas))
for z in [10, 9, 8, 7, 6, 5, 0]:
    row_r, row_B = [], []
    for b in betas:
        r, B = s.boost(b, z, 'ssb')
        row_r.append(f"{r:.6f}")
        row_B.append(f"{B:.6f}")
    print(f"z={z:<3} r: " + "  ".join(row_r))
    print(f"      B: " + "  ".join(row_B))

print("\nCONSTANT-G check at z=10 (paper's approximation) at the new couplings:")
for b in [0.27, 0.42]:
    r, B = s.boost(b, 10, 'const')
    print(f"  beta={b}: D ratio {r:.6f}, boost {B:.3f}x")

print("\nAnalytic mode-matching (no Yukawa) vs solver (with Yukawa), beta=0.20, z=0:")
import math
beta = 0.20; eta = 1 + 2*beta**2
pp = (math.sqrt(1+24*eta)-1)/4; pm = (-math.sqrt(1+24*eta)-1)/4
cp = (1-pm)/(pp-pm); cm = 1-cp
a_ratio = 1/s.aSSB
r_analytic = cp*a_ratio**(pp-1) + cm*a_ratio**(pm-1)
r, B = s.boost(0.20, 0, 'ssb')
print(f"  analytic (mode_projection, no Yukawa): r = {r_analytic:.6f}")
print(f"  solver (proper SSB, with Yukawa):     r = {r:.6f}")
print(f"  difference is the Yukawa suppression at k = 1/R_L.")
