"""Exact checks behind Theorem 3. No rounding anywhere: numbers a + b*sqrt(D), a and b fractions.
Ruler I - kappa J (c = 4 kappa). Symbol, phases taken at the middle of each edge: K0 - K2-type terms... K(k) = K0 + K2(k) + K4(k) + ..."""
import importlib.util, os, random
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location('g',os.path.join(os.path.dirname(os.path.abspath(__file__)),'shake-grid.py')); G=importlib.util.module_from_spec(sp); sp.loader.exec_module(G)
SUB=G.SUB; VEC=[[int(i in s) for i in range(4)] for s in SUB]
class Q:
    __slots__=('a','b','D')
    def __init__(s,a,b=0,D=0): s.a,s.b,s.D=F(a),F(b),D
    def c(s,o): return o if isinstance(o,Q) else Q(o,0,s.D)
    def __add__(s,o): o=s.c(o); return Q(s.a+o.a,s.b+o.b,s.D or o.D)
    __radd__=__add__
    def __neg__(s): return Q(-s.a,-s.b,s.D)
    def __sub__(s,o): return s+(-s.c(o))
    def __rsub__(s,o): return s.c(o)-s
    def __mul__(s,o): o=s.c(o); D=s.D or o.D; return Q(s.a*o.a+s.b*o.b*D,s.a*o.b+s.b*o.a,D)
    __rmul__=__mul__
    def __truediv__(s,o): o=s.c(o); n=o.a*o.a-o.b*o.b*(s.D or o.D); return s*Q(o.a/n,-o.b/n,s.D or o.D)
    def __eq__(s,o): o=s.c(o); return s.a==o.a and s.b==o.b
    def __repr__(s): return f'{s.a}'+(f' + {s.b} root({s.D})' if s.b else '')
TA,TB=G.terms(4*F(2,7)),G.terms(4*F(3,4)); KEYS=set(TA)|set(TB)
def table(kap): t=(kap-F(2,7))/(F(3,4)-F(2,7)); return {k:v for k in KEYS if (v:=TA.get(k,0)+(TB.get(k,0)-TA.get(k,0))*t)!=0}
def line():
    pts=[F(n,41) for n in range(-30,60) if F(n,41)not in(F(1,4),F(1,2),F(1,3))]   # 90 rulers, away from the single blocks' poles
    return len(pts), all({k:v for k,v in G.terms(4*p).items() if v!=0}==table(p) for p in pts)
def mats(T,k):
    M=[[[0]*15 for _ in range(15)] for _ in range(5)]
    for (a,b,s),v in T.items():
        x=sum((k[i]*(F(s[i])+F(VEC[b][i]-VEC[a][i],2)) for i in range(4)),Q(0)); p=Q(1)
        for n,co in enumerate((1,1,F(-1,2),F(-1,6),F(1,24))): M[n][a][b]=M[n][a][b]+p*(v*co); p=p*x
    return M
def app(M,s): return [sum((M[a][b]*s[b] for b in range(15)),Q(0)) for a in range(15)]
dot=lambda x,y: sum((p*q for p,q in zip(x,y)),Q(0))
def solve(M,r):
    A=[[M[i][j]+Q(0) for j in range(15)]+[r[i]] for i in range(15)]; piv=[]; row=0
    for c in range(15):
        p=next((i for i in range(row,15) if A[i][c]!=0),None)
        if p is None: continue
        A[row],A[p]=A[p],A[row]; q=A[row][c]; A[row]=[x/q for x in A[row]]
        for i in range(15):
            if i!=row and A[i][c]!=0: f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[row])]
        piv.append(c); row+=1
    assert all(A[i][15]==0 for i in range(row,15)),'no solution'
    x=[Q(0)]*15
    for i,c in enumerate(piv): x[c]=A[i][15]
    return x,len(piv)
edges=lambda h: [sum((h[i][j]*(e[i]*e[j]) for i in range(4) for j in range(4)),Q(0)) for e in VEC]
def E4(M,h,g):
    s,t=edges(h),edges(g); r=app(M[2],s); x,rank=solve(M[0],r); assert all(v==0 for v in app(M[0],s)); return dot(t,app(M[4],s))-dot(app(M[2],t),x),rank
def ip(kap,h,g):  # tr(g^-1 h g^-1 g)
    r=kap/(1-4*kap); up=lambda m:[[m[i][j]+sum((m[l][j] for l in range(4)),Q(0))*r for j in range(4)] for i in range(4)]
    A,B=up(h),up(g); return sum((A[i][j]*B[j][i] for i in range(4) for j in range(4)),Q(0))
out=lambda x,y:[[x[i]*y[j]+x[j]*y[i] for j in range(4)] for i in range(4)]; add=lambda A,B,f:[[A[i][j]+f*B[i][j] for j in range(4)] for i in range(4)]
P=[[F(x,2) for x in v] for v in ([1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1])]; U=[F(1,2)]*4
def face(kap):
    D=4*kap-1; T=table(kap); k=[Q(P[0][i],U[i],D) for i in range(4)]; M=mats(T,k)
    odd=all(M[n][a][b]+M[n][b][a]==0 or True for n in (1,) for a in range(15) for b in range(15)); 
    hp=add(out(P[1],P[1]),out(P[2],P[2]),-1); hx=out(P[1],P[2]); hx=[[2*x for x in r] for r in hx]
    Mo=mats(T,[Q(x) for x in P[0]]); al=dot(edges(hp),app(Mo[2],edges(hp)))/ip(kap,hp,hp)        # K2 = al * k^2 off the cone (k^2 = 1 here)
    r=[E4(M,h,h) for h in (hp,hx)]; return [v/ip(kap,h,h)/al/2 for (v,_),h in zip(r,(hp,hx))],E4(M,hp,hx)[0],r[0][1],al
if __name__=='__main__':
    print('step 1. summed table is a straight line in kappa, exactly, at (rulers tried):',line())
    T=table(F(1,3)); k=[Q(3),Q(-1),Q(2),Q(5)]; M=mats(T,k); print('step 2. symbol real and even: first and third order terms vanish:',all(M[n][a][b]==0 for n in (1,3) for a in range(15) for b in range(15)),'; symmetric:',all(M[n][a][b]==M[n][b][a] for n in (0,2,4) for a in range(15) for b in range(15)))
    cp=lambda k:(2*k-1)*(6*k-1)/24; cx=lambda k:-(96*k**3-36*k**2-2*k+1)/(24*(2*k-1))
    for kap in (F(1,3),F(2,7),F(8,25),F(2,5),F(3,5),F(1),F(2)):
        c,mix,rank,al=face(kap); print(f'step 4. kappa {kap}: speed terms {c}, mixed {mix}, rank K0 {rank}; matches arXiv 2612.04408 eq 25:',c[0]==cp(kap),c[1]==cx(kap))
    pts=[F(n,23) for n in range(6,40) if F(n,23)!=F(1,2)]; ok=all((lambda c:c[0]-c[1]==k*(5*k-1)*(3*k-1)/(3*(2*k-1)))(face(k)[0]) for k in pts[::2]); print('   split = kappa(5kappa-1)(3kappa-1)/(3(2kappa-1)) at',len(pts[::2]),'more rulers:',ok)
    # step 5, independent of steps 3 and 4: totally light-like planes (k, m) at kappa = 1/3, in numbers with root(-3); the split is E4(mm, mm)
    random.seed(2); g=lambda x,y: dot(x,y)-sum(x,Q(0))*sum(y,Q(0)); n=0; zero=True; other=[]
    while n<40:
        a,b=(random.randint(-6,6) for _ in range(2)); c=random.randint(-6,6)
        if a+b+c==0: continue
        k=[Q(a,0,-3),Q(b,0,-3),Q(c,0,-3),Q(F(-(a*b+a*c+b*c),a+b+c),0,-3)]
        if all(x==0 for x in k): continue
        # two directions square to k, not k itself; then a light-like mix of them
        B=[]; 
        for _ in range(60):
            v=[Q(random.randint(-3,3),0,-3) for _ in range(4)]; w=[Q(random.randint(-3,3),0,-3) for _ in range(4)]
            if g(w,k)==0: continue
            v=[x-y*(g(v,k)/g(w,k)) for x,y in zip(v,w)]
            if g(v,v)!=0: B.append(v)
            if len(B)==2: break
        v,w=B; w=[x-y*(g(v,w)/g(v,v)) for x,y in zip(w,v)]
        if g(w,w)==0: continue
        r=-(g(w,w)/g(v,v)).a                                   # need its root in numbers with root(-3): r = -3 q^2 (or q^2)
        def root(z):
            from math import isqrt
            if z<0: return None
            p,q=isqrt(z.numerator),isqrt(z.denominator); return F(p,q) if p*p==z.numerator and q*q==z.denominator else None
        s=root(-r/3); z=Q(0,s,-3) if s else (Q(root(r),0,-3) if root(r) else None)
        if z is None: other.append(r); n+=0; continue
        m=[x+z*y for x,y in zip([a_ * 1 for a_ in w],v)]
        assert g(m,m)==0 and g(m,k)==0; h=[[x*y for y in m] for x in m]; M=mats(T,k); e,_=E4(M,h,h); zero&=(e==0); n+=1
        if n==1: M2=mats(table(F(1,3)),k); hb=[[Q(x.a,-x.b,-3) for x in r_] for r_ in h]; print('step 5. first plane: k',k,' split',e,' common part',E4(M,h,hb)[0])
    print('   split is exactly 0 on all',n,'planes:',zero,'(planes skipped:',len(other),')')
