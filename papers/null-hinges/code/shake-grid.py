"""Small bends of flat blocks (Regge), on the hypercubic grid cut into 24 four-dimensional blocks along the long diagonal.
Ruler: g(a,b) = a.b - c (a.u)(b.u), u = (1,1,1,1)/2. c = 0 ordinary grid (control); c = 4/3 ours, where sums of three edges are light rays.
Unknowns: the change of squared length of 15 edges at each point (one for each non-empty subset of the 4 steps).
Second variation of sum(area x missing angle) = -sum over blocks, triangles of dA dtheta; both are rational in the ruler, up to one common factor."""
import math, cmath, sys
from itertools import permutations, combinations
from fractions import Fraction as F
SUB = [s for k in range(1,5) for s in combinations(range(4), k)]; IX = {s:i for i,s in enumerate(SUB)}
def inv(M):
    n=len(M); A=[list(r)+[type(M[0][0])(i==j) for j in range(n)] for i,r in enumerate(M)]
    for i in range(n):
        p=max(range(i,n), key=lambda r: abs(A[r][i])); A[i],A[p]=A[p],A[i]; q=A[i][i]; A[i]=[x/q for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0: f=A[r][i]; A[r]=[x-f*y for x,y in zip(A[r],A[i])]
    return [r[n:] for r in A]
def block(c):
    """10x10 table for one block; same for all 24, since the ruler treats the four steps alike."""
    s=[[abs(i-j)-c*F((i-j)**2,4) for j in range(5)] for i in range(5)]
    W=[[(s[0][a]+s[0][b]-s[a][b])/2 for b in range(1,5)] for a in range(1,5)]; K=inv(W)
    G=[[F(0)]*5 for _ in range(5)]
    for a in range(4):
        for b in range(4): G[a+1][b+1]=K[a][b]
    for a in range(1,5): G[a][0]=G[0][a]=-sum(G[a][1:])
    G[0][0]=-sum(G[0][1:]); E=list(combinations(range(5),2)); T={}
    for i,j in E:
        D=G[i][i]*G[j][j]-G[i][j]**2; tri=[v for v in range(5) if v not in (i,j)]
        dG=lambda p,q,e: (G[p][e[0]]*G[e[1]][q]+G[p][e[1]]*G[e[0]][q])/2
        for m in range(3):
            o=tri[m]; e=tuple(v for v in tri if v!=o); w=s[o][e[0]]+s[o][e[1]]-s[e[0]][e[1]]
            for f in E:
                N=dG(i,j,f)-G[i][j]/2*(dG(i,i,f)/G[i][i]+dG(j,j,f)/G[j][j]); T[e,f]=T.get((e,f),0)-w*N/(8*D)
    return T
def terms(c):
    """list of (row edge, col edge, shift of col base minus shift of row base, value), summed over the 24 blocks"""
    T=block(c); R={}
    for p in permutations(range(4)):
        base=lambda i: tuple(int(m in p[:i]) for m in range(4)); typ=lambda e: IX[tuple(sorted(p[e[0]:e[1]]))]
        for (e,f),v in T.items():
            k=(typ(e),typ(f),tuple(y-x for x,y in zip(base(e[0]),base(f[0])))); R[k]=R.get(k,0)+v
    return {k:v for k,v in R.items() if v!=0}
if __name__=='__main__':
    T=block(F(0)); print('table symmetric (control):', all(T.get((e,f),0)==T.get((f,e),0) for e,f in T))
    print('largest entry of the summed table as the ruler nears ours, c = 4/3 - eps:')
    for eps in (F(1,10),F(1,100),F(1,1000),F(1,10**6)): R=terms(F(4,3)-eps); print('  eps',eps,' before summing',float(max(abs(v) for v in block(F(4,3)-eps).values())),' after',float(max(abs(v) for v in R.values())))
    R=terms(F(4,3)-F(1,10**6)); big=sorted(((abs(v),k) for k,v in R.items()),reverse=True)[:8]
    for v,k in big: print('   ',round(float(v),1),SUB[k[0]],SUB[k[1]],k[2])
