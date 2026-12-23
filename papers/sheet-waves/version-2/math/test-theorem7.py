"""WHAT THEOREM 7 NEEDS FROM THE FIRST PAPER, 2026-12-23. The quadratic action is built here afresh, from the linearized holonomy (w n sums), in exact fractions, as a power series in k; no code of the first paper is used.
STATEMENTS, written before the run. (P0) Phi_0 has rank 5, kernel = the ten constant metrics h(e_S,e_S); the block on the five edges of 3 and 4 steps is invertible. (P1) Phi(k) is even in k and symmetric: Phi_1 = Phi_3 = 0.
(P2) s0^T Phi_2(k) s0 with s0 = h(e_S,e_S) is a nonzero multiple of the linearized Einstein form k^2 h:h - k^2 (tr h)^2 - 2 |hk|^2 + 2 tr h h(k,k), indices raised by g^-1 (polynomial identity in 4 + 10 unknowns).
(P3) with k = chi chit, m = chi psit, the action at order 4 is [chit psit]^4 F(chi), F of degree 8; at kappa = 1/3, F = 0 identically (a second proof of Theorem 7, by algebra).
(P4) the wave w of (12) and the null shift d, all q: w^T Phi(k0) = 0 and w^T Phi'(k0)[d] w = 0.
CONTROLS THAT MUST FAIL: F at kappa = 0.4 and 0.6 (nonzero, but zero to first order at the threefold axis); F at 0.2 must vanish (larger symmetry); P4 at kappa = 0.4; P4 with d not null-orthogonal; P0 rank with the null triangles dropped.
CORRECTION OF P4's CONTROLS after the first run (runs/first-t7-P4.txt), written before the second: the first controls could not fail. With w -> e^(2 pi i/3) w under the cyclic
symmetry of axes 1, 2, 3, w^T Phi'[d] w is zero by symmetry for every d except the one null shift of matching character, so (1,0,0,0) tests nothing new; and the derivative vanished at kappa = 0.4 too, where w is
not a wave. So the derivative's zero is a property of w, not of 1/3; what 1/3 supplies is that w solves the wave equations. NEW CONTROLS, predicted nonzero: the derivative along the null shift of matching
character for w with cos(q/2) replaced by cos(q/2) + 0.3, and for w with its two-step edges doubled; at both values of kappa.
CONTROL FOR P3, added after its first run (runs/first-t7-P3.txt), whose count of terms was taken of a part that vanishes by itself: the same exact code at kappa = 5/16 and 13/36, where the result must be nonzero and
divisible by the form of P3; and the two halves of the sum at 1/3 must each be nonzero.
Criterion: exact zero for P0-P3; P4 in floats, 1e-12 against terms of size 1."""
import sys
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
import numpy as np, sympy as sp
S=[c for n in range(1,5) for c in combinations(range(4),n)]; IX={s:i for i,s in enumerate(S)}; vec=lambda s:tuple(int(i in s) for i in range(4))
sys.path.insert(0,'.'); from regge import rings, root
def lin():
    """every triangle (P|Q) at 0: list of (S, x, coefficient) of rho, linear in the edge changes; background free"""
    cells=[]; 
    for x in product((-1,0),repeat=4):
        for o in permutations(range(4)):
            y=list(x); ch=[tuple(y)]
            for i in o: y[i]+=1; ch.append(tuple(y))
            cells.append(tuple(ch))
    RG=rings(cells); out=[]
    for P in S:
        for Q in S:
            if set(P)&set(Q): continue
            p,q=np.array(vec(P)),np.array(vec(Q)); t=tuple(sorted([(0,0,0,0),tuple(p),tuple(p+q)])); R=RG[t]; co={}
            def ten(a,b):   # h of a simplex as a map edge -> symmetric matrix, in grid coordinates
                V=sorted(set(t)|{a,b},key=sum); st=[tuple(np.subtract(V[i+1],V[i])).index(1) for i in range(4)]; H={}
                def add(i,j,M,c): 
                    if i<j: e=(tuple(np.nonzero(np.subtract(V[j],V[i]))[0]),V[i]); H.setdefault(e,np.zeros((4,4),object)); H[e]=H[e]+c*M
                for i in range(4):
                    for j in range(i,4):
                        M=np.zeros((4,4),object); M[:]=Fr(0); a_,b_=st[i],st[j]
                        if i==j: M[a_,a_]=Fr(1); add(i,i+1,M,1)
                        else: M[a_,b_]=M[b_,a_]=Fr(1,2); add(i,j+1,M,1); add(i+1,j+1,M,-1); add(i,j,M,-1); add(i+1,j,M,1)
                return H
            N=len(R); Hs=[ten(R[k],R[(k+1)%N]) for k in range(N)]; Om={}
            for k in range(N):
                w=[np.array(x) for x in (*t,R[(k+1)%N])]; A=np.array([x-w[0] for x in w[1:]]); n=np.array([int(round((-1)**i*np.linalg.det(np.delete(A,i,1)))) for i in range(4)])
                nn=int(n@n); 
                for e in set(Hs[k])|set(Hs[(k+1)%N]):
                    D=Hs[(k+1)%N].get(e,0*np.eye(4,dtype=object))-Hs[k].get(e,0*np.eye(4,dtype=object)); a=D.dot(n)*Fr(1,nn) if True else 0; c=a.dot(n)*Fr(1,2*nn); u=a-c*n
                    assert (D-np.outer(u,n)-np.outer(n,u)==0).all(); Om[e]=Om.get(e,0)+np.outer(u,n)
            r1=np.array(R[0]); r2=np.array(R[1]); vol=int(round(np.linalg.det([r1,r2,p,p+q]))) if True else 0
            r1=r1-0; 
            for e,O in Om.items():
                o0=np.array((0,0,0,0)); val=(r1@O@r2-r2@O@r1)*Fr(1,2)/abs(vol)
                if val!=0: co[e]=val
            out.append((P,Q,co))
    return out
LIN=lin()
def coef(P,Q,kap):  # half dD/d(sides)
    l=lambda n:n-kap*n*n; a,b=len(P),len(Q); p,q,r=l(a),l(b),l(a+b); return {(P,(0,0,0,0)):q+r-p,(Q,vec(P)):p+r-q,(tuple(sorted(P+Q)),(0,0,0,0)):p+q-r}
def series(kap,drop=False):
    """Phi_n as dict (n) -> 15x15 of polynomials in k, with i^n absorbed; needs only orders 0..4"""
    R,*k=sp.ring('k1:5',sp.QQ); Ph=[[[R(0)]*15 for _ in S] for _ in range(5)]
    for P,Q,co in LIN:
        W=coef(P,Q,kap)
        if drop and sorted((len(P),len(Q)))==[1,2]: continue
        for (Sa,xa),ca in W.items():
            for (Sb,xb),cb in co.items():
                c=Fr(ca)*cb
                if c==0: continue
                th=R(0)
                for a in range(4): th+=sp.QQ(2*int(xb[a]-xa[a])+int(a in Sb)-int(a in Sa),2)*k[a]
                pw=R(1); f=1
                for n in range(5):
                    if n: pw=pw*th; f*=n
                    s_=(1,1,-1,-1,1)[n]; Ph[n][IX[Sa]][IX[Sb]]+=pw*sp.QQ(int(c.numerator)*s_,int(c.denominator)*f)
    return R,k,Ph
def full(kap,k,d=None):
    H=np.zeros((15,15),complex)
    for P,Q,co in LIN:
        for (Sa,xa),ca in coef(P,Q,kap).items():
            for (Sb,xb),cb in co.items():
                v=np.array(xb)-np.array(xa)+(np.array(vec(Sb))-np.array(vec(Sa)))/2; H[IX[Sa],IX[Sb]]+=float(ca)*float(cb)*np.exp(1j*(v@k))*(1 if d is None else 1j*(v@d))
    return H
job=sys.argv[1]; T=Fr(1,3) if len(sys.argv)<3 else Fr(sys.argv[2]); B=[IX[s] for s in S if len(s)>=3]
if job=='P012':
    for drop in(False,True):
        R,k,Ph=series(T,drop); M0=sp.Matrix(15,15,lambda i,j:sp.Rational(str(Ph[0][i][j].coeff(1)))); print('CONTROL null triangles dropped' if drop else 'P0',': rank Phi_0',M0.rank(),'; block on the five long edges, determinant',M0.extract(B,B).det())
        ker=[sp.Matrix([vec(s)[a]*vec(s)[b] for s in S]) for a in range(4) for b in range(a,4)]; print('   Phi_0 on the ten constant metrics all zero:',all((M0*v).is_zero_matrix for v in ker),'symmetric:',M0==M0.T)
        if drop: break
        print('P1: Phi_1 = 0:',all(x==0 for r in Ph[1] for x in r),' Phi_3 = 0:',all(x==0 for r in Ph[3] for x in r),' Phi_2, Phi_4 symmetric:',all(Ph[n][i][j]==Ph[n][j][i] for n in(2,4) for i in range(15) for j in range(15)))
        h=sp.Matrix(4,4,lambda i,j:sp.Symbol('h%d%d'%(min(i,j),max(i,j)))); K=sp.Matrix(sp.symbols('k1:5')); s0=[sum(vec(s)[a]*vec(s)[b]*h[a,b] for a in range(4) for b in range(4)) for s in S]
        Q2=sp.expand(sum(s0[i]*s0[j]*Ph[2][i][j].as_expr() for i in range(15) for j in range(15) if Ph[2][i][j]!=0)); gi=sp.eye(4)-sp.ones(4,4); k2=(K.T*gi*K)[0]; hk=h*gi*K; tr=(gi*h).trace()
        EH=sp.expand(k2*(gi*h*gi*h).trace()-k2*tr**2-2*(hk.T*gi*hk)[0]+2*tr*(K.T*gi*h*gi*K)[0]); mon=sp.Poly(EH,*K,*sorted(h.free_symbols,key=str)).terms()[0]; pq=sp.Poly(Q2,*K,*sorted(h.free_symbols,key=str)); r=pq.coeff_monomial(mon[0])/mon[1]; print('P2: Q2 =',r,'x linearized Einstein form, remainder',sp.expand(Q2-r*EH))
if job=='P3':
    R,k,Ph=series(T); Z,*g=sp.ring('c1 c2 x1 x2 y1 y2 w',sp.QQ); c1,c2,x1,x2,y1,y2,w=g; W=w**2+w+1 if T==Fr(1,3) else w**2+1; red=lambda p:p.rem(W); w2=-1-w
    cov=lambda a1,a2,b1,b2:[3*a1*b1*(i==0)+a2*b2*(i==3)+a1*b2*A+a2*b1*C for i,(A,C) in enumerate(((w2,w),(w,w2),(Z(1),Z(1)),(w2,w)))]
    if T!=Fr(1,3):   # CONTROL, any kappa = (1 + 1/t^2)/4 with t rational; w is now the imaginary unit
        tn=root(1/(4*T-1)); N=((1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)); h=sp.QQ(1,2); it=sp.QQ(tn.denominator,tn.numerator)
        cov=lambda a1,a2,b1,b2:[((a1*b2+a2*b1)*N[0][i]+w*(a1*b2-a2*b1)*N[1][i]+(a1*b1-a2*b2)*N[2][i]+(a1*b1+a2*b2)*it)*h for i in range(4)]
    K=[red(v) for v in cov(c1,c2,x1,x2)]; m=[red(v) for v in cov(c1,c2,y1,y2)]; gm=1/(1-4*T)*T; ip=lambda a,b:red(sum(p*q for p,q in zip(a,b))+sum(a)*sum(b)*sp.QQ(gm.numerator,gm.denominator)); print('k, m null and orthogonal:',ip(K,K)==0,ip(K,m)==0,ip(m,m)==0)
    pw=[[Z(1)] for _ in K]
    for a in range(4):
        for n in range(4): pw[a].append(red(pw[a][-1]*K[a]))
    memo={}
    def sub(p):
        t=Z(0)
        for mon,c in p.terms():
            if mon not in memo:
                q=Z(1)
                for a,n in enumerate(mon): q=red(q*pw[a][n]) if n else q
                memo[mon]=q
            t+=memo[mon]*c
        return t
    s0=[red(sum((m[a] for a in s),Z(0))**2) for s in S]; P2=[[sub(x) for x in r] for r in Ph[2]]; r2=[red(sum((red(P2[i][j]*s0[j]) for j in range(15) if P2[i][j]!=0),Z(0))) for i in range(15)]
    M0=sp.Matrix(15,15,lambda i,j:sp.Rational(str(Ph[0][i][j].coeff(1)))); inv=M0.extract(B,B).inv(); x=[Z(0)]*15
    for a,i in enumerate(B): x[i]=-sum((r2[j]*sp.QQ(int(inv[a,b].p),int(inv[a,b].q)) for b,j in enumerate(B)),Z(0))
    q=lambda v:sp.QQ(int(v.p),int(v.q)); print('all fifteen order-2 equations hold:',all(red(r2[i]+sum((x[j]*q(M0[i,j]) for j in B),Z(0)))==0 for i in range(15)))
    E=Z(0); E1=Z(0)
    for i in range(15):
        E+=x[i]*r2[i]; E1+=x[i]*r2[i]            # 2 Phi2(s0,x) + Phi0(x,x) = Phi2(s0,x) by the order-2 equation
        l=sum((red(sub(Ph[4][i][j])*s0[j]) for j in range(15) if Ph[4][i][j]!=0),Z(0)); E+=red(s0[i]*l)
    E=red(E); E1=red(E1); br=red((x1*y2-x2*y1)**4); fo=c1**8+14*c1**4*c2**4+c2**8; fo=fo if T!=Fr(1,3) else None
    print(f'P3 at kappa = {T}: action at order 4 identically zero: {E==0}; its two halves have {len(E1.terms())} and {len(red(E-E1).terms())} terms')
    if fo is not None:
        lead=(br*fo).rem(W); mon,c=lead.terms()[0]; ce=dict(E.terms()).get(mon,sp.QQ(0)); q0=ce/c; f=lambda k:Fr(8,3)*k*(5*k-1)*(3*k-1)*(4*k-1)/(2*k-1)
        print('   equal to C [chit psit]^4 (c1^8 + 14 c1^4 c2^4 + c2^8):',red(E-lead*q0)==0,', C =',q0,'; prediction written before the run, from the two values of job F, (8/3) kappa (5 kappa-1)(3 kappa-1)(4 kappa-1)/(2 kappa-1) =',f(T))
if job in('F','P4'):
    def Ef(kap,z,zt,t):
        gi=np.linalg.inv(np.eye(4)-kap*np.ones((4,4))); n=np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2; one=np.ones(4)/2; tn=np.sqrt(complex(1/(4*kap-1)))
        cov=lambda c,x:(c[0]*x[1]+c[1]*x[0])*n[0]+1j*(c[0]*x[1]-c[1]*x[0])*n[1]+(c[0]*x[0]-c[1]*x[1])*n[2]+(c[0]*x[0]+c[1]*x[1])/tn*one
        kk=cov(z,(1,zt)); m=cov(z,(-.4,1.)); assert max(abs(kk@gi@kk),abs(kk@gi@m),abs(m@gi@m))<1e-12; s0=np.array([(m@np.array(vec(s)))**2 for s in S]); nr=(1+.4*zt)**4; o=[]
        for q in(t,t/2): H=full(kap,q*kk); r=H@s0; xx=-np.linalg.solve(H[np.ix_(B,B)],r[B]); s=s0.copy(); s[B]+=xx; o.append(s@H@s/q**4/nr)
        return (4*o[1]-o[0])/3
    if job=='F':
        r=np.roots([1,0,0,0,14,0,0,0,1]); z0=min(r,key=abs); form=lambda z:1+14*z**4+z**8
        for kap in(1/3,.2,.4,.6):
            v=[(z,Ef(kap,(1,z),.35-.2j,.05),Ef(kap,(1,z),-.6+.1j,.05)) for z in(0.,.3+.2j,-.5+.4j)]; print(f'kappa {kap:.4f}: F/form',[f'{a/form(z):.5f}|{b/form(z):.5f}' for z,a,b in v],' near the threefold axis, steps 0, .01, .02:',[f'{abs(Ef(kap,(1,z0+e),.35-.2j,.05)):.4f}' for e in(0,.01,.02)])
    else:
        rng=np.random.default_rng(3)
        for kap in(1/3,.4):
            for w in(np.exp(2j*np.pi/3),np.exp(-2j*np.pi/3)):
                for q in rng.uniform(.2,6,2):
                    wa=[1,w,w*w]; s=np.zeros(15,complex); c=np.cos(q/2)
                    for a in range(3): bc=tuple(b for b in range(3) if b!=a); s[IX[(a,)]]=s[IX[bc]]=wa[a]; s[IX[(a,3)]]=s[IX[bc+(3,)]]=wa[a]*c
                    k0=np.array([0,0,0,q]); u=np.exp(2j*np.pi/3); e1=abs(s@full(kap,k0)).max(); ds=[abs(s@full(kap,k0,np.array(d))@s) for d in((1,u,u*u,0),(1,u*u,u,0),(1,0,0,0),(1,-1,0,0))]
                    sa=s.copy(); sb=s.copy()
                    for a in range(3):
                        bc=tuple(b for b in range(3) if b!=a); sa[IX[(a,3)]]+=.3*wa[a]; sa[IX[bc+(3,)]]+=.3*wa[a]; sb[IX[bc]]*=2
                    cn=[max(abs(v@full(kap,k0,np.array(d))@v) for d in((1,u,u*u,0),(1,u*u,u,0))) for v in(sa,sb)]; print(f'   NEW CONTROLS: cosine changed {cn[0]:.3f}, two-step edges doubled {cn[1]:.3f}')
                    print(f'P4 kappa {kap:.3f} q {q:.2f}: wave equations {e1:.0e}; derivative along the two null shifts {ds[0]:.0e} {ds[1]:.0e}; CONTROL shifts not null-orthogonal {ds[2]:.2f} {ds[3]:.2f}')
