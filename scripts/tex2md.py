#!/usr/bin/env python3
"""Annotated edition of the paper: LaTeX -> Markdown with every provenance tag printed.

The PDF hides the tags. Here each one is printed with what it points to:
  [L: Theorem.name]  proved in the Lean library (look it up in audit-output.txt),
  [N: script.py]     output of a script in solvers/,
  [C: ...]           conditional result.
Usage: python3 scripts/tex2md.py paper/screened-dark-sector-v4.tex paper/screened-dark-sector-v4.md

Copyright (c) 2026 Jundy'Von Gomez / Ace's Of Diamonds Technologies LLC.
Licensed under the Apache License, Version 2.0 (see LICENSE).
"""
import re, sys, pathlib
src = pathlib.Path(sys.argv[1]).read_text(); out = pathlib.Path(sys.argv[2])
src = re.sub(r'(?<!\\)%.*', '', src)
pre, body = src.split(r'\begin{document}'); body = body.split(r'\end{document}')[0]
macros = {'codedoi': re.search(r'\\newcommand\{\\codedoi\}\{([^}]*)\}', pre).group(1)}
def tag(kind,arg):
    k={'lean':'L','script':'N','cond':'C'}[kind]
    names=', '.join(x.strip() for x in arg.split(',') if x.strip())
    return f'<sup>[{k}: {names}]</sup>'
def roman(n):
    v=[(10,'X'),(9,'IX'),(5,'V'),(4,'IV'),(1,'I')]; r=''
    for a,s in v:
        while n>=a: r+=s; n-=a
    return r
# numbering
# Section and table numbers are Arabic when the preamble says so (as the PDF prints them),
# Roman otherwise; after \\appendix, sections are lettered and equations restart as A1, A2, ...
secfmt=str if r'\renewcommand{\thesection}{\arabic{section}}' in pre else roman
tabfmt=str if r'\renewcommand{\thetable}{\arabic{table}}' in pre else roman
labels={}; cnt={'sec':0,'eq':0,'fig':0,'tab':0}; app=None; seclist=[]; eqnums=[]
for m in re.finditer(r'\\appendix\b|\\section\{|\\begin\{equation\}|\\begin\{figure\*?\}|\\begin\{table\*?\}|\\label\{([^}]*)\}', body):
    t=m.group(0)
    if t==r'\appendix': app=0; continue
    if t.startswith(r'\section{'):
        if app is None: cnt['sec']+=1; cur=('sec',secfmt(cnt['sec'])); seclist.append(cur[1]+'.')
        else: app+=1; cnt['eq']=0; cur=('sec',chr(64+app)); seclist.append('Appendix '+cur[1]+':')
    elif 'equation' in t: cnt['eq']+=1; cur=('eq',(chr(64+app) if app else '')+str(cnt['eq'])); eqnums.append(cur[1])
    elif 'figure' in t: cnt['fig']+=1; cur=('fig',str(cnt['fig']))
    elif 'table' in t: cnt['tab']+=1; cur=('tab',tabfmt(cnt['tab']))
    else: labels[m.group(1)]=cur[1]
bib=re.findall(r'\\bibitem\{([^}]*)\}',body); bnum={k:i+1 for i,k in enumerate(bib)}
def brace(s,i):
    d=0
    for j in range(i,len(s)):
        if s[j]=='{': d+=1
        elif s[j]=='}':
            d-=1
            if d==0: return j
    raise ValueError
def sub_cmd(s,name,f):
    while True:
        m=re.search(r'\\'+name+r'\{',s)
        if not m: return s
        j=brace(s,m.end()-1); s=s[:m.start()]+f(s[m.end():j])+s[j+1:]
def text_part(t):
    t=t.replace('---','—').replace('--','–').replace('``','“').replace("''",'”')
    t=t.replace(r'\%','%').replace(r'\&','&').replace(r'\_','_').replace('~',' ')
    t=re.sub(r'\\ ',' ',t); t=t.replace(r'\,',' ')
    return t
FN=[]
def inline(t):
    t=sub_cmd(t,'footnote',lambda a:(FN.append(inline(a)) or '')+f'[^{len(FN)}]')
    t=re.sub(r'\\(lean|script|cond)\{([^}]*)\}',lambda m:tag(m.group(1),m.group(2)),t); t=re.sub(r'\\(lit|dead|nonum|protect)\b\s*','',t)
    t=t.replace(r'\codedoi',macros['codedoi'])
    t=sub_cmd(t,'cite',lambda a:'['+', '.join(str(bnum.get(k.strip(),'?')) for k in a.split(','))+']')
    t=re.sub(r'\\eqref\{([^}]*)\}',lambda m:'('+labels.get(m.group(1),'?')+')',t)
    t=re.sub(r'\\ref\{([^}]*)\}',lambda m:labels.get(m.group(1),'?'),t)
    t=re.sub(r'\\label\{[^}]*\}','',t)
    for n,w in [('textit','*'),('emph','*'),('textbf','**')]:
        t=sub_cmd(t,n,lambda a,w=w:w+a+w)
    t=sub_cmd(t,'texttt',lambda a:'`'+a.replace(r'\_','_')+'`'); t=sub_cmd(t,'textsc',lambda a:a)
    t=sub_cmd(t,'textsuperscript',lambda a:'<sup>'+a+'</sup>'); t=t.replace(r'\tiny','')
    t=t.replace(r'\leftmoon',r'\text{☾}')
    parts=re.split(r'(\$[^$]*\$)',t)
    t=''.join(p if p.startswith('$') else text_part(p) for p in parts)
    t=re.sub(r'[ \t]*\n[ \t]*',' ',t); t=re.sub(r' {2,}',' ',t)
    return t.strip()
def table(env):
    cap=re.search(r'\\caption\{',env); j=brace(env,cap.end()-1); caption=inline(env[cap.end():j])
    lab=re.search(r'\\label\{([^}]*)\}',env); n=labels.get(lab.group(1),'') if lab else ''
    tab=re.search(r'\\begin\{tabular\}\{.*?\}\n(.*?)\\end\{tabular\}',env,re.S).group(1)
    tab=re.sub(r'\\(toprule|midrule|bottomrule)','',tab).replace(r'\tabularnewline',r'\\').replace(r'\raggedright','')
    rows=[r for r in (x.strip() for x in tab.split(r'\\')) if r]
    rows=[[inline(c) for c in re.split(r'(?<!\\)&',r)] for r in rows]
    md=[f'**Table {n}.** {caption}','','| '+' | '.join(rows[0])+' |','|'+'---|'*len(rows[0])]
    md+=['| '+' | '.join(r)+' |' for r in rows[1:]]
    return '\n'+'\n'.join(md)+'\n'
def figure(env):
    cap=re.search(r'\\caption\{',env); j=brace(env,cap.end()-1); caption=inline(env[cap.end():j])
    lab=re.search(r'\\label\{([^}]*)\}',env); n=labels.get(lab.group(1),'')
    img=re.search(r'\\includegraphics(\[.*?\])?\{([^}]*)\}',env).group(2)
    png=pathlib.Path(img).with_suffix('.png').as_posix()
    return f'\n![Figure {n}]({png})\n\n**Figure {n}.** {caption}\n'
eqit=iter(eqnums)
def equation(env):
    n=next(eqit)  # every equation environment is numbered in the PDF, labelled or not
    e=re.sub(r'\\label\{[^}]*\}','',env)
    tags=''.join(tag(k,a) for k,a in re.findall(r'\\(lean|script|cond)\{([^}]*)\}',e))
    e=re.sub(r'\\(?:lean|script|cond)\{[^}]*\}','',e); e=re.sub(r'\\(lit|dead|nonum)\b','',e)
    e=e.replace(r'\leftmoon',r'\text{☾}').strip()
    e=re.sub(r'\n\s*\n','\n',e)
    return f'\n$$\n{e} \\tag{{{n}}}\n$$\n'+(f'{tags}\n' if tags else '')
title=inline(re.search(r'\\title\{(.*?)\}\n',body,re.S).group(1).replace('\\\\',' '))
author=re.search(r'\\author\{(.*?)\}',body).group(1); aff=re.search(r'\\affiliation\{(.*?)\}',body).group(1)
email=re.search(r'\\email\{(.*?)\}',body).group(1); date=re.search(r'\\date\{(.*?)\}',body).group(1)
abstract=inline(re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}',body,re.S).group(1))
main=body.split(r'\maketitle')[1]
bibtxt=re.search(r'\\begin\{thebibliography\}\{\d+\}(.*?)\\end\{thebibliography\}',main,re.S).group(1)
main=main.split(r'\begin{thebibliography}')[0]
main=re.sub(r'\\begin\{(table\*?)\}.*?\\end\{\1\}',lambda m:table(m.group(0)),main,flags=re.S)
main=re.sub(r'\\begin\{(figure\*?)\}.*?\\end\{\1\}',lambda m:figure(m.group(0)),main,flags=re.S)
main=re.sub(r'\\begin\{equation\}(.*?)\\end\{equation\}',lambda m:'\x00EQ'+str(len(eqs.append(equation(m.group(1))) or eqs)-1)+'\x00',main,flags=re.S) if (eqs:=[]) is not None else main
main=main.replace(r'\appendix','')
main=main.replace(r'\begin{acknowledgments}',r'\section*{Acknowledgments}'); main=main.replace(r'\end{acknowledgments}','')
def sections(t):
    # brace-matched titles, so math such as $U(1)_{B-L}$ survives; numbers from the pass above
    it=iter(seclist); o=[]; i=0
    while (m:=re.compile(r'\\section(\*?)\{').search(t,i)):
        j=brace(t,m.end()-1); ttl=t[m.end():j]
        o.append(t[i:m.start()]+('\n## '+ttl+'\n' if m.group(1) else f'\n## {next(it)} '+ttl+'\n')); i=j+1
    return ''.join(o)+t[i:]
main=sections(main)
blocks=re.split(r'\n\s*\n',main); res=[]
for b in blocks:
    b=b.strip()
    if not b: continue
    pieces=re.split(r'(\x00EQ\d+\x00)',b); o=[]
    for p in pieces:
        m=re.fullmatch(r'\x00EQ(\d+)\x00',p)
        if m: o.append(eqs[int(m.group(1))])
        elif p.strip().startswith(('## ','**Table','![Figure','**Figure','|')): o.append(p.strip())
        elif p.strip(): o.append(inline(p))
    res.append('\n'.join(o))
items=re.split(r'\\bibitem\{([^}]*)\}',bibtxt)[1:]
bibmd=[f'{bnum[items[i]]}. '+inline(items[i+1]) for i in range(0,len(items),2)]
doc=[f'# {title}','',f'**{author}** — {aff} — {email}','',f'*{date}*','','> Converted from `screened-dark-sector-v4.tex` by `scripts/tex2md.py`. **Annotated edition.** Every number carries its provenance tag, which the PDF hides: <sup>[L: name]</sup> = proved by that theorem in the Lean library (listed in `audit-output.txt`), <sup>[N: name]</sup> = output of that script in `solvers/`, <sup>[C: ...]</sup> = conditional result. Section, table, figure and equation numbers follow the PDF; the PDF is authoritative for layout.','','## Abstract','',abstract,'']
doc+=['\n\n'.join(res),'']+[f'[^{i+1}]: {f}' for i,f in enumerate(FN)]+['','## References','']+bibmd
out.write_text('\n'.join(doc)+'\n')
left=re.findall(r'\\[a-zA-Z]+',re.sub(r'\$\$.*?\$\$|\$[^$]*\$','',out.read_text(),flags=re.S))
print('leftover commands outside math:',sorted(set(left)))
