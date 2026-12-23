"""Independent test of the null-hinges paper. Predictions: review/attack.md. No code shared with the paper. Usage: python null-hinges-attack.py <kappa as a fraction>"""
import itertools as I, random, sys
from fractions import Fraction as F
from mpmath import mp, mpf, matrix, det, expj, sqrt
mp.dps=50
SUB=[S for r in range(1,5) for S in I.combinations(range(4),r)]; IX={S:i for i,S in enumerate(SUB)}
e=lambda S:tuple(int(i in S) for i in range(4)); add=lambda a,b:tuple(x+y for x,y in zip(a,b)); sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def d4(M): return round(sum((1 if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0 else -1)*M[0][p[0]]*M[1][p[1]]*M[2][p[2]]*M[3][p[3]] for p in I.permutations(range(4))))
def simplex(y,p):
    v=[y]
    for i in p: v.append(add(v[-1],e((i,))))
    return v
ALL=[(p,simplex(y,p)) for y in I.product((-1,0,1),repeat=4) for p in I.permutations(range(4))]
def normal(pts):   # integer covector that vanishes on a tetrahedron
    r=[sub(x,pts[0]) for x in pts[1:]]; return [d4([[int(j==a) for j in range(4)]]+r) for a in range(4)]
def strain(p,v):   # h(e_a,e_b) as {(edge start, S): coefficient}
    H={}
    def edge(i,j): return (v[i],tuple(sorted(p[i:j]))) if j>i else None
    for a in range(4):
        for b in range(a,4):
            t={}
            if a==b: t[edge(a,a+1)]=F(1)
            else:
                for (i,j,c) in ((a,b+1,1),(a,b,-1),(a+1,b+1,-1),(a+1,b,1)):
                    if edge(i,j): t[edge(i,j)]=t.get(edge(i,j),0)+F(c,2)
            H[p[a],p[b]]=H[p[b],p[a]]=t
    return H
def comb(*ts):
    o={}
    for c,t in ts:
        for k,x in t.items(): o[k]=o.get(k,0)+c*x
    return {k:x for k,x in o.items() if x}
def bend(P,Q):     # rho of the hinge 0, e_P, e_P+e_Q
    tri=[(0,)*4,e(P),add(e(P),e(Q))]; S=[s for s in ALL if all(t in s[1] for t in tri)]; loop=[S[0]]; rest=S[1:]
    while rest:
        n=next(s for s in rest if len(set(s[1])&set(loop[-1][1]))==4); loop.append(n); rest.remove(n)
    assert len(set(loop[0][1])&set(loop[-1][1]))==4
    cen=[[sum(x[a] for x in s[1])-5*0 for a in range(4)] for s in loop]; m=len(loop)
    turn=sum(d4([e(P),e(Q),cen[i],cen[(i+1)%m]]) for i in range(m)); sg=1 if turn>0 else -1
    Om={}
    for i in range(m):
        A,B=loop[i],loop[(i+1)%m]; n=normal([x for x in A[1] if x in B[1]]); a=next(j for j in range(4) if n[j]); 
        HA,HB=strain(*A),strain(*B); D={k:comb((1,HB[k]),(-1,HA[k])) for k in HA}   # u = e_a/n_a, w = D u - n (u D u)/2
        w=[comb((F(1,n[a]),D[b,a]),(-F(n[b],2*n[a]**2),D[a,a])) for b in range(4)]
        for b in range(4):
            for c in range(4): Om[b,c]=comb((1,Om.get((b,c),{})),(n[c],w[b]))
    nu={(b,c):d4([e(P),e(Q),e((b,)),e((c,))]) for b in range(4) for c in range(4)}; b,c=next(k for k in nu if nu[k]); r=comb((F(sg,nu[b,c]),Om[b,c]))
    assert all(comb((1,Om[k]),(-nu[k]*sg,r))=={} for k in nu),'holonomy is not a rotation about the hinge'
    return r
H={(P,Q):bend(P,Q) for P in SUB for Q in SUB if not set(P)&set(Q)}; assert len(H)==50
cls=lambda P,Q:{(1,1):'A',(1,2):'B',(1,3):'C',(2,2):'D'}[tuple(sorted((len(P),len(Q))))]
def hess(kap,k,skip=''):
    L=lambda S:len(S)-kap*len(S)**2; M=matrix(15,15); ph=lambda x,S:expj(sum(k[a]*(x[a]+mpf(e(S)[a])/2) for a in range(4)))
    for (P,Q),r in H.items():
        if cls(P,Q) in skip: continue
        R=tuple(sorted(P+Q)); p,q,s=L(P),L(Q),L(R); o=(0,)*4; row=[(ph(x,S),IX[S],mpf(c.numerator)/c.denominator) for (x,S),c in r.items()]
        for x,S,c in ((o,P,q+s-p),(e(P),Q,p+s-q),(o,R,p+q-s)):
            u=c/ph(x,S)
            for f,j,c2 in row: M[IX[S],j]+=u*f*c2
    return M
def herm(M): return max(abs(M[i,j]-M[j,i].conjugate()) for i in range(15) for j in range(15))/max(abs(M[i,j]) for i in range(15) for j in range(15))
def speeds(kap,n,q):   # the two t with omega = |q|(1 + t q^2)
    def f(t):
        tau=q*(1+t*q*q)*sqrt(4*kap-1)/2; M=hess(kap,[q*x+tau for x in n]); return det(M[4:15,4:15])
    def root(g,a,b,c):
        fa,fb,fc=g(a),g(b),g(c)
        for _ in range(60):
            h1,h2=b-a,c-b; d1,d2=(fb-fa)/h1,(fc-fb)/h2; A=(d2-d1)/(h2+h1); B=A*h2+d2; D=mp.sqrt(B*B-4*A*fc); E=B+D if abs(B+D)>abs(B-D) else B-D; x=c-2*fc/E
            if abs(x-c)<mpf(10)**-20: return x
            a,b,c,fa,fb,fc=b,c,x,fb,fc,g(x)
        raise SystemExit('no root')
    r1=root(f,mpf('-.05'),mpf('.01'),mpf('.04')); r2=root(lambda t:f(t)/(t-r1),mpf('-.06'),mpf('.012'),mpf('.045')); return r1,r2
if __name__=='__main__':
    fr=F(sys.argv[1]); kap=mpf(fr.numerator)/fr.denominator; random.seed(11); s=kap*(3*kap-1)*(5*kap-1)/(6*(2*kap-1)); k=[mpf(random.random()) for _ in range(4)]
    print(f'kappa {fr}: not Hermitian by {mp.nstr(herm(hess(kap,k)),2)}; with class B left out {mp.nstr(herm(hess(kap,k,"B")),2)}; with class C left out {mp.nstr(herm(hess(kap,k,"C")),2)}',flush=True)
    ax=((1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1))
    for t in range(4):
        v=[random.gauss(0,1) for _ in range(4)]; m=sum(v)/4; v=[mpf(x-m) for x in v]; m=sum(v)/4; v=[x-m for x in v]; N=sqrt(sum(x*x for x in v)); n=[x/N for x in v]; I_=[sum(a*b for a,b in zip(n,x))/2 for x in ax]
        c=[-(1+sum(x**4 for x in I_))/144-sg*I_[0]*I_[1]*I_[2]/(12*sqrt(3)) for sg in (1,-1)]
        for q in (mpf('.08'),mpf('.04')):
            a,b=speeds(kap,n,q); d=abs(a-b); print(f'  direction {t} |q| {mp.nstr(q,2)}: c+ {mp.nstr(a,8)} c- {mp.nstr(b,8)} | difference {mp.nstr(d,5)}'+(f' over s {mp.nstr(d/abs(s),7)}' if abs(s)>1e-9 else f' | mean {mp.nstr((a+b)/2,8)} equation (19) {mp.nstr(c[0],8)} or, axis reversed, {mp.nstr(c[1],8)}'),flush=True)
