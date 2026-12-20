#!/usr/bin/env python3
# MaNGA sample-floor galaxy size: checks the R_eff ≈ 3 kpc assumption behind
# reading the gas–star cap at 5 kpc (MaNGASample.manga_2e11_beta_5kpc).
# Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. Licensed under the Apache License, Version 2.0 (see LICENSE).
#
# Input: SDSS DR17 MaNGA DRPall catalog (75 MB), fetched with
#   wget https://data.sdss.org/sas/dr17/manga/spectro/redux/v3_1_1/drpall-v3_1_1.fits
# Needs: numpy, scipy, astropy.
# Run Nov 20 2026: N = 1300 (1286 unique galaxies), median R_eff = 2.97 kpc,
#   16–84%: 1.59–5.02 kpc. So 5 kpc ≈ 1.7 R_eff at the sample floor.
import sys

import numpy as np
from astropy.cosmology import Planck18 as cosmo
from astropy.io import fits

path = sys.argv[1] if len(sys.argv) > 1 else "drpall-v3_1_1.fits"
d = fits.open(path)[1].data
m = d["nsa_elpetro_mass"] / 0.674**2           # catalog mass is in Msun/h^2
z = d["nsa_z"]
re = d["nsa_elpetro_th50_r"]                   # half-light radius, arcsec
sel = (m > 5e9) & (m < 1e10) & (z > 0.007) & (z < 0.15) & (re > 0)
kpc = re[sel] * cosmo.kpc_proper_per_arcmin(z[sel]).value / 60
print("N =", sel.sum(), " median R_eff =", np.median(kpc), "kpc  16-84%:", np.percentile(kpc, [16, 84]))
_, ix = np.unique(d["mangaid"][sel], return_index=True)
print("unique galaxies N =", len(ix), " median R_eff =", np.median(kpc[ix]), "kpc")
