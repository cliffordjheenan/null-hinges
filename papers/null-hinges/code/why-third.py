"""Where does the bending of a gravity wave sit on the grid? For one hand of wave (h = mm, k and m spanning a light-like plane) the bend at a triangle of area bivector B should go as p(B)^2, p = k^m.
Tabulated: (area x bend)/p(B)^2 for each kind of triangle, and the sum of p(B)^4 over each kind, against the split."""
import importlib.util, os, cmath, math, random
from itertools import permutations, combinations
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location('g',os.path.join(os.path.dirname(os.path.abspath(__file__)),'shake-grid.py')); G=importlib.util.module_from_spec(sp); sp.loader.exec_module(G)
SUB=G.SUB; IX=G.IX; VEC=[[int(i in s) for i in range(4)] for s in SUB]
def solve(M,r):
    n=len(M); A=[list(M[i])+[r[i]] for i in range(n)]; row=0; piv=[]
    for c in range(n):
        p=max(range(row,n),key=lambda i:abs(A[i][c]),default=None)
        if p is None or abs(A[p][c])<1e-9: continue
        A[row],A[p]=A[p],A[row]; q=A[row][c]; A[row]=[x/q for x in A[row]]
        for i in range(n):
            if i!=row and A[i][c]!=0: f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[row])]
        piv.append(c); row+=1
    x=[0j]*n
    for i,c in enumerate(piv): x[c]=A[i][n]
    return x,row
def bends(c):
    """{triangle (first step set, second step set): {(edge, shift from triangle base): area x change of angle}}, exact, summed over blocks round it"""
    s=[[abs(i-j)-c*F((i-j)**2,4) for j in range(5)] for i in range(5)]
    W=[[(s[0][a]+s[0][b]-s[a][b])/2 for b in range(1,5)] for a in range(1,5)]; K=G.inv(W); g=[[F(0)]*5 for _ in range(5)]
    for a in range(4):
        for b in range(4): g[a+1][b+1]=K[a][b]
    for a in range(1,5): g[a][0]=g[0][a]=-sum(g[a][1:])
    g[0][0]=-sum(g[0][1:]); E=list(combinations(range(5),2)); R={}
    dG=lambda p,q,e:(g[p][e[0]]*g[e[1]][q]+g[p][e[1]]*g[e[0]][q])/2
    N={(ij,f):dG(*ij,f)-g[ij[0]][ij[1]]/2*(dG(ij[0],ij[0],f)/g[ij[0]][ij[0]]+dG(ij[1],ij[1],f)/g[ij[1]][ij[1]]) for ij in E for f in E}
    for p in permutations(range(4)):
        base=[tuple(int(m in p[:i]) for m in range(4)) for i in range(5)]
        for ij in E:
            t=[v for v in range(5) if v not in ij]; key=(tuple(sorted(p[t[0]:t[1]])),tuple(sorted(p[t[1]:t[2]]))); D=R.setdefault(key,{})
            for f in E:
                if N[ij,f]!=0:
                    kk=(IX[tuple(sorted(p[f[0]:f[1]]))],tuple(y-x for x,y in zip(base[t[0]],base[f[0]]))); D[kk]=D.get(kk,0)-N[ij,f]
    return R
def run(kap,seed=1,fam=1,quiet=False):
    c=4*kap; T=G.terms(c); random.seed(seed); kf=float(kap); r=kf/(1-4*kf)
    # orthonormal frame: three space directions square to u, and time
    P=[[.5,.5,-.5,-.5],[.5,-.5,.5,-.5],[.5,-.5,-.5,.5]]; u=[.5]*4; t=math.sqrt(4*kf-1)
    n=[random.gauss(0,1) for _ in range(3)]; L=math.sqrt(sum(x*x for x in n)); n=[x/L for x in n]; a=[random.gauss(0,1) for _ in range(3)]
    d=sum(x*y for x,y in zip(a,n)); a=[x-d*y for x,y in zip(a,n)]; L=math.sqrt(sum(x*x for x in a)); a=[x/L for x in a]
    b=[n[1]*a[2]-n[2]*a[1],n[2]*a[0]-n[0]*a[2],n[0]*a[1]-n[1]*a[0]]
    k=[sum(n[j]*P[j][i] for j in range(3))+t*u[i] for i in range(4)]; m=[sum((a[j]+fam*1j*b[j])*P[j][i] for j in range(3)) for i in range(4)]
    M=[[[0j]*15 for _ in range(15)] for _ in range(3)]
    for (x,y,s),v in T.items():
        q=sum(k[i]*(s[i]+(VEC[y][i]-VEC[x][i])/2) for i in range(4)); v=float(v)
        M[0][x][y]+=v; M[1][x][y]-=v*q*q/2; M[2][x][y]+=v*q**4/24
    ap=lambda A,s:[sum(A[i][j]*s[j] for j in range(15)) for i in range(15)]
    s0=[sum(m[i]*e[i] for i in range(4))**2 for e in VEC]; w=ap(M[1],s0); x,rank=solve(M[0],w); split=sum(p*q for p,q in zip(s0,ap(M[2],s0)))-sum(p*q for p,q in zip(w,x))
    pB=lambda X,Y:(lambda A,B:sum(k[i]*A[i] for i in range(4))*sum(m[i]*B[i] for i in range(4))-sum(k[i]*B[i] for i in range(4))*sum(m[i]*A[i] for i in range(4)))([int(i in X) for i in range(4)],[int(i in Y) for i in range(4)])
    out={}; S={}
    for (X,Y),D in bends(c).items():
        mid=[(3*0+ (int(i in X))+(int(i in X or i in Y)))/2 for i in range(4)]; tot=0
        for (e,sh),v in D.items():
            q=sum(k[i]*(sh[i]+VEC[e][i]/2-mid[i]/2*1) for i in range(4)); tot+=float(v)*(-q*q/2*s0[e]-x[e])
        cl=(len(X),len(Y)); p=pB(X,Y); out.setdefault(cl,[]).append(tot/p**2); S[cl]=S.get(cl,0)+p**4
    return split,out,S,rank
if __name__=='__main__':
    for kap in (F(2,5),F(34,100),F(3334,10000),F(33334,100000),F(8,25)):
        for fam in (1,):
            sp_,out,S,rank=run(kap,fam=fam); print(f'kappa {float(kap):.5f} rank {rank} split {abs(sp_):.6f}')
            for cl in sorted(out):
                v=out[cl]; a=sum(v)/len(v); print('   ',cl,len(v),'bend/p^2 =',f'{a.real:.5f}{a.imag:+.5f}i',' spread',f'{max(abs(x-a) for x in v):.1e}','  sum p^4',f'{abs(S[cl]):.6f}','  over split',f'{(S[cl]/sp_).real:.4f}{(S[cl]/sp_).imag:+.4f}i')
