#!/usr/bin/env python3
"""Amendment 4 vetting: isolated (>300 kpc from MW and M31), gas-rich galaxies in McConnachie (2012; Jan 2021
version, NearbyGalaxies_Jan2021_PUBLIC.fits from CADC), with YES/NO flags for stellar and gas kinematics.
Blind by design: no velocity value is printed. Usage: python3 scripts/lg_candidates.py NearbyGalaxies.fits

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import struct, math, sys
d=open(sys.argv[1],"rb").read()
def read_header(i):
    cards=[]
    while True:
        blk=d[i:i+2880]; i+=2880
        for k in range(36):
            c=blk[80*k:80*k+80].decode("ascii","replace"); cards.append(c)
            if c.startswith("END"): return cards,i
cards,i=read_header(0); i+=((5262+2879)//2880)*2880
cards,i=read_header(i)
h={c[:8].strip():c[10:].split("/")[0].strip().strip("'").strip() for c in cards if "=" in c[:10]}
cols=[];off=0
for n in range(1,int(h["TFIELDS"])+1):
    t=h[f"TFORM{n}"]; w=int(t[:-1]) if t.endswith("A") else {"E":4,"I":2,"J":4}[t]
    cols.append((h[f"TTYPE{n}"],off,t)); off+=w
W=int(h["NAXIS1"]); rows=[]
for r in range(int(h["NAXIS2"])):
    b=d[i+r*W:i+(r+1)*W]; row={}
    for name,o,t in cols:
        if t.endswith("A"): row[name]=b[o:o+int(t[:-1])].decode().strip()
        elif t=="E": row[name]=struct.unpack(">f",b[o:o+4])[0]
        else: row[name]=struct.unpack(">h",b[o:o+2])[0]
    rows.append(row)
def radec(ra,dec):
    hh,mm,ss=[float(v) for v in ra.split(":")]; s=-1 if dec.strip().startswith("-") else 1
    dd,dm,ds=[abs(float(v)) for v in dec.split(":")]
    return math.radians(15*(hh+mm/60+ss/3600)), math.radians(s*(dd+dm/60+ds/3600))
def xyz(ra,dec,D):
    a,dl=radec(ra,dec); return (D*math.cos(dl)*math.cos(a),D*math.cos(dl)*math.sin(a),D*math.sin(dl))
bad=lambda v: v!=v or abs(v)>=99.0
dist=lambda r: 10**(r["dmod"]/5+1)/1000
GC=xyz("17:45:40.04","-29:00:28.1",8.2)
M31=xyz("0:42:44.3","41:16:9",785.0)
print("name             D_sun  D_MW  D_M31  logM*(M/L_V=1)  M_HI/1e6 | stars: sigma rot | gas: rot sigma")
for r in sorted(rows,key=lambda r: 0 if bad(r["dmod"]) else dist(r)):
    if bad(r["dmod"]) or bad(r["Vmag"]): continue
    D=dist(r); p=xyz(r["RA"],r["Dec"],D); dmw=math.dist(p,GC); dm=math.dist(p,M31)
    if dmw<=300 or dm<=300 or bad(r["MHI"]) or r["MHI"]<=0: continue
    MV=r["Vmag"]-r["dmod"]-3.1*(0 if bad(r["EB-V"]) else r["EB-V"])
    lm=-0.4*(MV-4.83)
    f=lambda c: "Y" if not bad(r[c]) and r[c]!=0 else "-"
    print(f"{r['GalaxyName']:16s} {D:6.0f} {dmw:5.0f} {dm:6.0f}   {lm:5.2f}          {r['MHI']:8.2f} |    {f('sigma_s')}     {f('vrot_s')}   |    {f('vrot_g')}    {f('sigma_g')}")
