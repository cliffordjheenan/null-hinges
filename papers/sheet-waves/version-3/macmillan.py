"""Makes paper-macmillan.tex, the same text set after Macmillan's mathematical books of the 1870s, from paper.tex, so that the text has one source. Needs ../clifford.sty, ../paper-grain.png and ../paper-ground.jpg.
Then: tectonic -X compile paper-macmillan.tex -Z search-path=.."""
import re
s=open('paper.tex').read(); body=s[s.index(r'\begin{document}')+16:]
title=re.search(r'\\title\{(.*?)\}\n',body).group(1); date=re.search(r'\\date\{(.*?)\}',body).group(1); body=body[body.index(r'\maketitle')+10:]
for k in ('theorem','lemma','corollary','proposition'): body=body.replace(r'\begin{%s}'%k,r'\begin{cliffordstatement}{%s}'%k.capitalize()).replace(r'\end{%s}'%k,r'\end{cliffordstatement}')
for k in ('proof','figure','table'): body=body.replace('{%s}'%k,'{clifford%s}'%k)
body=re.sub(r'(\\begin\{clifford(?:figure|table)\})(?:\[[a-z!]*\])?\n\\centering',r'\1',body).replace(r'\begin{abstract}'+'\n'+r'\noindent ',r'\begin{abstract}'+'\n').replace(r'\begin{thebibliography}{99}\small',r'\begin{thebibliography}{99}')
body=re.sub(r'(\\(?:sub)?section\{[^$\n]*)\$\\kappa=\\frac13\$\}',r'\1\\texorpdfstring{\\third}{kappa = 1/3}}',body)   # headings are set in capitals; the formula is not
# the page is narrower than the plain edition's: these displays are set on two lines
def split(old,new):
    global body
    assert body.count(old)==1,old
    body=body.replace(old,r'\begin{gathered}'+'\n'+new+'\n'+r'\end{gathered}')
split(r"\tfr12(H-H^{-1})=\sinh(tB)=mB,\qquad m=t\,f(\tfr14t^2D),\quad f(z^2)=\frac{\sinh z}{z},",r"\tfr12(H-H^{-1})=\sinh(tB)=mB,\\ m=t\,f(\tfr14t^2D),\quad f(z^2)=\frac{\sinh z}{z},")
split(r"N(\alpha):\quad y\to y+\alpha u',\qquad v\to v+\alpha\cdot y+\tfr12|\alpha|^2u'+\text{const},\qquad u'=u-n ,",r"N(\alpha):\quad y\to y+\alpha u',\qquad u'=u-n ,\\ v\to v+\alpha\cdot y+\tfr12|\alpha|^2u'+\text{const},")
split(r"\pm\tfr12\log r\,(\cot B+\cot D),\qquad \pm\tfr12\log r\,(\cot ACB-\cot ADB).",r"\pm\tfr12\log r\,(\cot B+\cot D),\\ \pm\tfr12\log r\,(\cot ACB-\cot ADB).")
split(r"Q(k;h)=Q_2+Q_4+O(k^6),\qquad Q_4=s_h^{\top}\Phi_4s_h-(\Phi_2s_h)^{\top}\Phi_0^{-1}(\Phi_2s_h),",r"Q(k;h)=Q_2+Q_4+O(k^6),\\ Q_4=s_h^{\top}\Phi_4s_h-(\Phi_2s_h)^{\top}\Phi_0^{-1}(\Phi_2s_h),")
split(r"s_a=s_{bc}=w_a,\qquad s_{a4}=s_{bc4}=w_a\cos\tfr q2,\qquad s_4=s_{123}=s_{1234}=0 .",r"s_a=s_{bc}=w_a,\qquad s_{a4}=s_{bc4}=w_a\cos\tfr q2,\\ s_4=s_{123}=s_{1234}=0 .")
split(r"\delta(p_{ab}+M\bar w_a)+L_a=0,\quad\delta(p_{ac}+M\bar w_a)+L_a=0,\quad\delta N\bar w_a-L_a=0 .",r"\delta(p_{ab}+M\bar w_a)+L_a=0,\quad\delta(p_{ac}+M\bar w_a)+L_a=0,\\ \delta N\bar w_a-L_a=0 .")
for a,b in ((r"&&\text{on the lower sheet},",r"&&\text{(lower)},"),(r"&&\text{on the upper sheet}.",r"&&\text{(upper)}.")): assert body.count(a)==1; body=body.replace(a,b)
head=r'''% Made from paper.tex by macmillan.py; edit that file, not this one. Set after Macmillan's mathematical books of the 1870s (clifford.sty).
\documentclass[10pt]{article}
\usepackage{amsmath}
\usepackage{clifford}
\usepackage{tikz}
\setrunninghead{Exact waves and the Laplace equation}
\medmuskip=4mu plus 2mu minus 2mu
\usepackage[hidelinks]{hyperref}
\usepackage{xurl}
\newcommand{\bone}{\mathbf{1}}
\newcommand{\tfr}[2]{{\textstyle\frac{#1}{#2}}}
\newcommand{\br}[1]{[#1]}
\DeclareMathOperator{\tr}{tr}
\DeclareRobustCommand{\third}{$\kappa=\frac13$}
\begin{document}
\title{@@}
\author{Clifford James Heenan\\[0.2\baselineskip]{\normalfont\small Independent}}
\date{@@}
\maketitle'''
for x in (title,date): head=head.replace('@@',x,1)
open('paper-macmillan.tex','w').write(head+body)
