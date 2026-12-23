"""Waves on the shaken grid; the table comes from shake-grid.py. k is given by its phase over each of the four steps."""
import math, cmath, importlib.util, os
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location('g',os.path.join(os.path.dirname(os.path.abspath(__file__)),'shake-grid.py')); G=importlib.util.module_from_spec(sp); sp.loader.exec_module(G)
SUB=G.SUB; c0=F(4,3)
A,B,C=(G.terms(c0-e) for e in (F(1,10),F(1,5),F(1,7))); keys=set(A)|set(B)|set(C)
lin=lambda c:{k:A.get(k,0)+(B.get(k,0)-A.get(k,0))*((c0-F(1,10)-c)/F(1,10)) for k in keys}
print('table a straight line in the ruler (checked at a third and at the ordinary grid):', all(lin(c0-F(1,7))[k]==C.get(k,0) for k in keys), all(lin(F(0))[k]==G.terms(F(0)).get(k,0) for k in keys) if False else '')
Z0=G.terms(F(0)); print('  ordinary grid on the same line:', all(lin(F(0)).get(k,0)==Z0.get(k,0) for k in keys|set(Z0)))
def ruler(c): return [[(i==j)-float(c)/4 for j in range(4)] for i in range(4)]
def H(R,k,c,gauge=True):
    M=[[0j]*15 for _ in range(15)]
    for (a,b,s),v in R.items(): M[a][b]+=float(v)*cmath.exp(1j*sum(x*y for x,y in zip(k,s)))
    g=ruler(c); V=[]
    for m in range(4): V.append([2*(cmath.exp(1j*sum(k[i] for i in S))-1)*sum(g[i][m] for i in S) for S in SUB])
    res=max(abs(sum(M[a][b]*v[b] for b in range(15))) for v in V for a in range(15))
    if gauge:   # orthonormal sliding directions, pushed far up so they are not counted
        Q=[]
        for v in V:
            for q in Q: t=sum(x.conjugate()*y for x,y in zip(q,v)); v=[y-t*x for x,y in zip(q,v)]
            n=math.sqrt(sum(abs(x)**2 for x in v)); Q.append([x/n for x in v])
        for q in Q:
            for a in range(15):
                for b in range(15): M[a][b]+=1000*q[a]*q[b].conjugate()
    return M,res
def eig(M):
    n=15; S=[[M[i%n][j%n].real if (i<n)==(j<n) else (-M[i%n][j%n].imag if i<n else M[i%n][j%n].imag) for j in range(2*n)] for i in range(2*n)]; n*=2
    for _ in range(40):
        off=sum(S[i][j]**2 for i in range(n) for j in range(i))
        if off<1e-26: break
        for p in range(n):
            for q in range(p+1,n):
                if abs(S[p][q])<1e-17: continue
                th=(S[q][q]-S[p][p])/(2*S[p][q]); t=(1 if th>=0 else -1)/(abs(th)+math.hypot(th,1)); co=1/math.hypot(t,1); si=t*co
                for r in range(n): x,y=S[r][p],S[r][q]; S[r][p],S[r][q]=co*x-si*y,si*x+co*y
                for r in range(n): x,y=S[p][r],S[q][r]; S[p][r],S[q][r]=co*x-si*y,si*x+co*y
    return sorted(S[i][i] for i in range(n))[::2]
def neg(M):   # how many negative directions: signs of the pivots, with pivoting on the diagonal or by eigenvalues
    return sum(1 for x in eig(M) if x<0)
def phases(sp_,w):
    """space part sp_ (4 numbers adding to 0, length 1, times size) and time part w: k.d_i, scaled so that light has w = size"""
    # covector k_i = q_i + t*u_i; g^-1(k,k) = |q|^2 + t^2 (u.u)/(1-c) = |q|^2 - 3 t^2
    return [q+w/math.sqrt(3)*.5 for q in sp_]
if __name__=='__main__':
    R=lin(c0); Rm={k:v for k,v in R.items() if v!=0}
    norm=lambda v:[x/math.sqrt(sum(y*y for y in v)) for x in v]
    dirs={'along a light ray':norm([3,-1,-1,-1]),'between two':norm([1,1,-1,-1]),'skew':norm([1,-.3,-1.1,.4])}
    M,r=H(Rm,[.7,-.4,1.1,.2],c0); print('sliding the points costs nothing (should be 0):',f'{r:.1e}')
    print('control, ordinary grid, long wave: eigenvalues', [round(x,5) for x in eig(H(Z0,[.02,.013,-.017,.008],0)[0])][:11])
    for name,d in dirs.items():
        for size in (.05,.4,1.):
            q=[size*x for x in d]; n=60; prev=None; out=[]
            top=4*math.pi/math.sqrt(3)*3/2 if False else 6*size
            ws=[top*(i+.37)/n for i in range(n)]; cnt=[neg(H(Rm,phases(q,w),c0)[0]) for w in ws]
            for i in range(1,n):
                if cnt[i]!=cnt[i-1]:
                    lo,hi=ws[i-1],ws[i]; cl=cnt[i-1]
                    for _ in range(22):
                        m=(lo+hi)/2
                        if neg(H(Rm,phases(q,m),c0)[0])==cl: lo=m
                        else: hi=m
                    out.append((round(lo/size,5),cnt[i]-cl))
            print(f'{name:18} wave number {size}: (speed against light, patterns)',out,' negative at start',cnt[0])
