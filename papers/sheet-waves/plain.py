"""Makes paper.tex (REVTeX, two columns) from paper-macmillan.tex, so that the text has one source. Then: tectonic -X compile paper.tex"""
import re
s=open('paper-macmillan.tex').read(); body=s[s.index(r'\begin{document}')+16:]
title=re.search(r'\\title\{(.*?)\}\n',body).group(1); date=re.search(r'\\date\{(.*?)\}',body).group(1); ab=re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}',body,re.S).group(1); body=body[body.index(r'\end{abstract}')+14:]
for a,b in ((r'\\begin\{cliffordstatement\}\{(\w+)\}',lambda m:r'\begin{%s}'%m.group(1).lower()),):
    out=[];stack=[]
    for part in re.split(r'(\\begin\{cliffordstatement\}\{\w+\}|\\end\{cliffordstatement\})',body):
        m=re.match(a,part)
        if m: stack.append(m.group(1).lower()); part=r'\begin{%s}'%stack[-1]
        elif part==r'\end{cliffordstatement}': part=r'\end{%s}'%stack.pop()
        out.append(part)
    body=''.join(out)
for a,b in (('cliffordproof','proof'),('cliffordfigure','figure'),('cliffordtable','table')): body=body.replace('{%s}'%a,'{%s}'%b)
body=body.replace(r'\begin{figure}','\\begin{figure}\n\\centering').replace(r'\begin{table}','\\begin{table}\n\\centering').replace('Table 1',r'Table~\ref{tab:w}').replace('Table 2',r'Table~\ref{tab:a}')
caps=[m.start() for m in re.finditer(r'\\end\{table\}',body)]; body=body[:caps[0]]+'\\label{tab:w}\n'+body[caps[0]:caps[1]]+'\\label{tab:a}\n'+body[caps[1]:]
head=r'''% Made from paper-macmillan.tex by plain.py; edit that file, not this one.
\documentclass[aps,prd,reprint,superscriptaddress,nofootinbib]{revtex4-2}
\usepackage{amsmath,amssymb,amsthm,tikz}
\usepackage[hidelinks]{hyperref}
\usepackage{xurl}
\newtheorem{theorem}{Theorem}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{lemma}[theorem]{Lemma}
\newcommand{\bone}{\mathbf{1}}
\newcommand{\tfr}[2]{{\textstyle\frac{#1}{#2}}}
\DeclareMathOperator{\tr}{tr}
\begin{document}
\title{%s}
\author{Clifford James Heenan}
\affiliation{Independent}
\date{%s}
\begin{abstract}%s\end{abstract}
\maketitle
'''.replace('%s','@@')
for x in (title,date,ab): head=head.replace('@@',x,1)
open('paper.tex','w').write(head+body)
