#!/usr/bin/env python3
# Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC. All rights reserved; see LICENSE-PIPELINE.
"""Check a manuscript against the compiled JVGPhysicsProver library.

Usage (repo root, after `lake build` and `lake env lean Audit.lean > audit-output.txt`):
    python3 scripts/check_paper.py paper/screened-dark-sector-predictions-v3.tex

Guards against MISFORMALIZATION and DRIFT between the paper and the proofs:
  1. UNTAGGED   every source line stating a number carries a provenance tag
                (\\lean{..} \\script{..} \\cond{..} \\lit \\dead \\nonum).
  2. UNKNOWN    every \\lean / \\cond name resolves to exactly one theorem.
  3. UNPROVEN   every cited theorem is in audit-output.txt with standard axioms
                only (no sorryAx, no custom axioms).
  4. UNVERIFIED a theorem that uses an input marked UNVERIFIED in its source
                string may only be cited with \\cond, never \\lean.
  5. VACUOUS    a cited theorem with substantive hypotheses has a witness in
                Theories/NonVacuity.lean whose docstring names it.
  6. DEAD       a retired number (scripts/dead_numbers.txt) appears only on a
                line tagged \\dead.
  7. SCRIPT     every \\script{x} names a file in solvers/.
  8. LIT        every \\lit line carries a \\cite.
Exit code 0 = PASS. Any finding = exit 1 with a list.

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
All rights reserved; see LICENSE-PIPELINE.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from gen_audit import scan  # noqa: E402

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TAG = re.compile(r"\\(lean|script|cond)\{([^}]*)\}|\\(lit|dead|nonum)\b")


# ---------------------------------------------------------------- library side
def library():
    files = sorted((ROOT / "JVGPhysicsProver").rglob("*.lean")) + sorted((ROOT / "1_TargetData").glob("*.lean"))
    theorems, text_of, file_of = [], {}, {}
    unverified_defs = set()
    project_defs = set()
    for f in files:
        src = f.read_text()
        for m in re.finditer(r"^def\s+(\S+)\s*:\s*Input\s*:=.*UNVERIFIED", src, re.M):
            unverified_defs.add(m.group(1))
        for m in re.finditer(r"^def\s+([^\s(:]+)", src, re.M):
            project_defs.add(m.group(1))
        names = scan(f)
        theorems += names
        # theorem text = from its header to the next top-level declaration
        blocks = re.split(r"(?m)^(?=(?:theorem|def|/--|/-!|end |macro|example)\b)", src)
        for b in blocks:
            mm = re.match(r"theorem\s+([^\s(:{\[]+)", b)
            if mm:
                full = [n for n in names if n.endswith("." + mm.group(1)) or n == mm.group(1)]
                for n in full:
                    text_of[n] = b
                    file_of[n] = f
    return theorems, text_of, file_of, unverified_defs, project_defs


def audit():
    p = ROOT / "audit-output.txt"
    if not p.exists():
        return None
    res = {}
    txt = p.read_text().replace("\n ", " ")
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", txt):
        ax = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
        res[m.group(1)] = ax
    return res


def substantive_hyps(block, project_defs):
    header = block.split(":=", 1)[0]
    hyps = []
    for g in re.findall(r"\(([^()]*(?:\([^()]*\)[^()]*)*)\)", header):
        if ":" not in g:
            continue
        typ = g.split(":", 1)[1]
        if not re.search(r"[≤<=≠→∀∃]", typ):
            continue
        t = re.sub(r"\^\s*\d+", "", typ)
        idents = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", t))
        nonzero_lit = re.search(r"(?<![\w.])(?:[2-9]|1\d|\d+\.\d+|\d+e-?\d+)", t)
        if ".value" in t or idents & project_defs or nonzero_lit:
            hyps.append(g.strip())
    return hyps


# ---------------------------------------------------------------- paper side
def strip_line(line):
    line = re.sub(r"(?<!\\)%.*", "", line)
    for cmd in ("cite", "ref", "eqref", "label", "lean", "script", "cond", "bibitem"):
        line = re.sub(r"\\" + cmd + r"\{[^}]*\}", " ", line)
    line = re.sub(r"\\includegraphics(\[[^\]]*\])?\{[^}]*\}", " ", line)
    line = re.sub(r"\\(begin|end)\{[^}]*\}(\{[^}]*\})?", " ", line)
    line = re.sub(r"\\[a-zA-Z]+", " ", line)          # command names
    line = re.sub(r"[\^_]\{[^}]*\}", " ", line)          # sub/superscript groups (exponents, labels)
    line = re.sub(r"[\^_]\d", " ", line)                 # single-digit sub/superscripts
    line = re.sub(r"\(\d\)", " ", line)                  # U(1), (1)...(vi)
    line = re.sub(r"\[\d+\]", " ", line)
    return line


CLAIM_NUM = re.compile(r"(?<![\w.])(\d+\.\d+|\d{2,}(?:\{?,\}?\d{3})*|\d+\s*\\?%)")


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        sys.exit(2)
    tex = pathlib.Path(sys.argv[1])
    lines = tex.read_text().splitlines()
    theorems, text_of, file_of, unverified_defs, project_defs = library()
    aud = audit()
    nonvac = (ROOT / "JVGPhysicsProver/Theories/NonVacuity.lean")
    nonvac_txt = nonvac.read_text() if nonvac.exists() else ""
    dead = []
    for row in (ROOT / "scripts/dead_numbers.txt").read_text().splitlines():
        if row.strip() and not row.startswith("#"):
            pat, why = row.split("\t", 1)
            dead.append((re.compile(pat), why))

    findings, cited = [], {}
    in_body = False
    for i, raw in enumerate(lines, 1):
        if "\\begin{document}" in raw:
            in_body = True
            continue
        if "\\begin{thebibliography}" in raw:
            break
        if not in_body or raw.lstrip().startswith("%"):
            continue
        code = re.sub(r"(?<!\\)%.*", "", raw)
        if re.match(r"\s*\\(date|begin\{tabular\}|begin\{table|begin\{figure|includegraphics)", code):
            continue
        tags = TAG.findall(code)
        kinds = {t[0] or t[2] for t in tags}
        nums = CLAIM_NUM.findall(strip_line(code))
        if nums and not kinds:
            findings.append(f"UNTAGGED   l.{i}: numbers {nums[:4]} without provenance tag")
        if "lit" in kinds and "\\cite" not in code:
            findings.append(f"LIT        l.{i}: \\lit without \\cite on the line")
        for pat, why in dead:
            if pat.search(code) and "dead" not in kinds:
                findings.append(f"DEAD       l.{i}: retired claim — {why}")
        for kind, arg, _ in tags:
            if kind == "script":
                for s in arg.split(","):
                    if not (ROOT / "solvers" / s.strip()).exists():
                        findings.append(f"SCRIPT     l.{i}: solvers/{s.strip()} not found")
            if kind in ("lean", "cond"):
                for name in [a.strip() for a in arg.split(",") if a.strip()]:
                    hits = [t for t in theorems if t == name or t.endswith("." + name)]
                    if len(hits) != 1:
                        findings.append(f"UNKNOWN    l.{i}: '{name}' matches {len(hits)} theorems")
                        continue
                    cited.setdefault(hits[0], []).append((i, kind))

    for full, uses in sorted(cited.items()):
        short = full.split(".")[-1]
        where = ",".join(str(u[0]) for u in uses)
        if aud is None:
            findings.append("UNPROVEN   audit-output.txt missing: run `lake env lean Audit.lean > audit-output.txt`")
            aud = {}
        if full not in aud:
            findings.append(f"UNPROVEN   {full} (l.{where}) not in audit-output.txt")
        elif not aud[full] <= STD_AXIOMS:
            findings.append(f"UNPROVEN   {full} (l.{where}) depends on {sorted(aud[full] - STD_AXIOMS)}")
        block = text_of.get(full, "")
        uses_unverified = [d for d in unverified_defs if re.search(r"\b" + re.escape(d) + r"\b", block)]
        if uses_unverified and any(k == "lean" for _, k in uses):
            findings.append(f"UNVERIFIED {full} (l.{where}) uses {uses_unverified}: cite with \\cond, not \\lean")
        hyps = substantive_hyps(block, project_defs)
        if hyps and f"`{short}`" not in nonvac_txt:
            findings.append(f"VACUOUS    {full} (l.{where}) has hypotheses {hyps[:2]} but no witness in NonVacuity.lean")

    n_l = sum(1 for u in cited.values() for _, k in u if k == "lean")
    n_c = sum(1 for u in cited.values() for _, k in u if k == "cond")
    print(f"check_paper: {tex.name}: {len(cited)} distinct theorems cited "
          f"({n_l} L-tags, {n_c} C-tags); {len(findings)} findings")
    for f in findings:
        print("  " + f)
    sys.exit(1 if findings else 0)


if __name__ == "__main__":
    main()
