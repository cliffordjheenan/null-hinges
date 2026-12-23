"""Regge's equations in n dimensions, from squared edge lengths only, any triangulation, exact fractions. Generalizes ../math/regge.py; shares no code with dims.py.
A hinge has n-1 vertices o, x_1..x_d (d = n-2), Gram matrix G of x_i - o, D = det G. Holonomy H = exp(t B), B = *(x_1^...^x_d), B^3 = D B; deficit angle = t sqrt|D|. Equation of the edge e: sum over hinges of t dD/ds_e.
Transport across a wall: as in ../math/null-hinge-lemma.md, Step 1, which does not depend on the dimension.
Added after the first runs, which repeat unchanged: c solves c^2 h11 - 2c(1+hq1) + q.hq = 0 with 1 + y1 = mu. The form q.hq/(1+hq1+mu) is 0/0 when 1+hq1 = -mu (met on a regular net, not in this folder); then c = (1+hq1-mu)/h11, the same root, checked by an assert. No other case changes."""
import sys; sys.path.insert(0,'../math'); sys.dont_write_bytecode=True
from regge import inv,mul,root,Fr
import math
from itertools import combinations as C
def det(A):
    if not A: return Fr(1)
    try: return inv(A)[1]
    except ZeroDivisionError: return Fr(0)
def ring(h,star):
    nb={}
    for q in star:
        a,b=[x for x in q if x not in h]; nb.setdefault(a,[]).append(b); nb.setdefault(b,[]).append(a)
    assert all(len(v)==2 for v in nb.values()),'hinge not interior'
    st=next(iter(nb)); R=[st,nb[st][0]]
    while True:
        a,b=nb[R[-1]]; x=b if a==R[-2] else a
        if x==st: break
        R.append(x)
    assert len(R)==len(star); return R
def gram(o,P,s): 
    d=[s(o,x) for x in P]; return [[d[i] if i==j else (d[i]+d[j]-s(P[i],P[j]))/2 for j in range(len(P))] for i in range(len(P))]
def tval(h,R,s):
    o,X=h[0],list(h[1:]); N=len(R); n=len(X)+2; rg=range(n); Gs=[gram(o,[R[k],R[(k+1)%N]]+X,s) for k in range(N)]; iv=[inv(g) for g in Gs]; H=None
    assert all(d<0 for _,d in iv),'not Lorentzian'
    for k in range(N):
        g0,h1=Gs[k],Gs[(k+1)%N]; hi=iv[(k+1)%N][0]; idx=[1,0]+list(range(2,n)); sg=[1,-1]+[1]*(n-2)
        D=[[sg[i]*sg[j]*g0[idx[i]][idx[j]]-h1[i][j] for j in rg] for i in rg]; q=list(D[1]); q[1]=q[1]/2
        hq=[sum(hi[i][j]*q[j] for j in rg) for i in rg]; hn=[hi[i][1] for i in rg]; mu=root(iv[k][1]/iv[(k+1)%N][1]); qq=sum(x*y for x,y in zip(q,hq)); den=1+hq[1]+mu; c=qq/den if den!=0 else (1+hq[1]-mu)/hn[1]; y=[u-c*v for u,v in zip(hq,hn)]; assert den!=0 or c*c*hn[1]-2*c*(1+hq[1])+qq==0
        Cm=[[Fr(0)]*n for _ in rg]; Cm[0][1]=Fr(1); Cm[1][0]=Fr(-1)
        for i in range(2,n): Cm[i][i]=Fr(1)
        T=[[Fr(int(i==j))+(y[i] if j==1 else 0) for j in rg] for i in rg]; S=mul(T,Cm); H=S if H is None else mul(S,H)
    Hi=inv(H)[0]; w=mul(Gs[0],[[(a-b)/2 for a,b in zip(r,p)] for r,p in zip(H,Hi)])[0][1]
    if w==0: return Fr(0)
    m=w/root(-iv[0][1]); D=det(gram(o,X,s))
    if D==0: return m
    x=float(m*m*D); r=math.sqrt(abs(x)); return float(m)*(1-x/6 if r<1e-4 else (math.asinh(r)/r if x>0 else math.asin(r)/r))
def grad(h,s):
    """d det G / d s_e for the edges e of the hinge h, by cofactors (G may be singular)"""
    o,X=h[0],list(h[1:]); d=len(X); G=gram(o,X,s); A=[[(-1)**(i+j)*det([[G[a][b] for b in range(d) if b!=j] for a in range(d) if a!=i]) for j in range(d)] for i in range(d)]
    out={}
    for i in range(d): out[(o,X[i])]=sum(A[i]); 
    for i,j in C(range(d),2): out[(X[i],X[j])]=-A[i][j]
    return out
def at_vertex(S,c,s):
    """left sides of the equations of all edges at the vertex c"""
    st=[tuple(sorted(q)) for q in S if c in q]; n=len(st[0])-1; H={}
    for q in st:
        for h in C(q,n-1):
            if c in h: H.setdefault(h,[]).append(q)
    E={}
    for h,Q in H.items():
        t=tval(h,ring(h,Q),s)
        for e,g in grad(h,s).items():
            if c in e: E[e]=E.get(e,0)+t*g
    return E,len(H)
