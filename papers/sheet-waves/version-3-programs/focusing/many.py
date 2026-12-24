"""Many sheets in a row, for waves that are not uniform. Run: python3 many.py (needs numpy)
Claim: if grad(phi_n) = Q_n y + bounded and phi_n solves the corner equations on a triangulation with bounded triangles, then tr Q_n = 0; parallel
light is carried by Y(x) = M x + bounded with M'' = 0 between sheets and M' -> M' + Q_n M at them; sqrt(det M) is concave while det M > 0; and where
det M = 0 all the light of the plane lies within a bounded distance of one line.
Marks, set before the first run:
 G1 the corner equations have a solution with mean Hessian Q if tr Q = 0 (residual < 1e-10) and none if tr Q is not 0 (residual > 1e-3)
 G2 max |Y - Mx| over a disc does not grow: radius 400 against radius 50, ratio below 1.3, with sheets whose lattices are unrelated
 G3 where det M = 0: the light's width across the line stays the same (ratio below 1.3) while its length grows as the radius (ratio above 6)
 G4 sqrt(det M) concave, and zero no later than 1/q^2 past the first sheet, q^2 = -det Q_1
 G5 control: with tr Q = +0.3 put in by hand (equation broken), sqrt(det M) is not concave
 G6 a small loop round a corner that is not the rim of the whole star: its first-order area change is NOT zero"""
import numpy as np
rng=np.random.default_rng(7); K=5
def cot(a,b): return a@b/(a[0]*b[1]-a[1]*b[0])
class Sheet:
    """K x K jittered grid, periodic under the lattice with columns B, each cell cut by a random diagonal; phi = yQy/2 + periodic"""
    def __init__(s,Q):
        s.B=np.array([[1.,0],[0,1]])*K+rng.uniform(-1.2,1.2,(2,2)); s.Bi=np.linalg.inv(s.B); s.Q=Q
        s.off=rng.uniform(-.28,.28,(K,K,2)); s.dia=rng.integers(0,2,(K,K))
        A=np.zeros((K*K,K*K)); r=np.zeros(K*K); s.tri={}
        for a in range(K):
            for b in range(K):
                for t in range(2):
                    v=s.corners(a,b,t); X=[s.pos(*w) for w in v]
                    for z in range(3):
                        i,j,k=z,(z+1)%3,(z+2)%3; c=cot(X[i]-X[k],X[j]-X[k])/2
                        assert np.linalg.det([X[1]-X[0],X[2]-X[0]])>0.02
                        I,J=[(v[q][0]%K)*K+v[q][1]%K for q in (i,j)]
                        # differences of yQy/2 seen from the base copy of each corner (first run: one copy for both, G1 failed)
                        li,lj=[X[q]-s.pos(v[q][0]%K,v[q][1]%K) for q in (i,j)]; h=lambda x:.5*x@Q@x
                        dI=h(X[i]-li)-h(X[j]-li); dJ=h(X[i]-lj)-h(X[j]-lj)
                        A[I,I]+=c;A[J,J]+=c;A[I,J]-=c;A[J,I]-=c; r[I]-=c*dI; r[J]+=c*dJ
        w=np.linalg.lstsq(A,r,rcond=None)[0]; s.res=abs(A@w-r).max(); s.w=w
    def direct(s):
        """largest |sum w (phi_j - phi_i)| over the corners, from the gradients that the rays use"""
        out=np.zeros(K*K)
        for a in range(-1,K+1):
            for b in range(-1,K+1):
                for t in range(2):
                    v=s.corners(a,b,t); X=[s.pos(*w) for w in v]; g=s.grad(sum(X)/3); ar=np.linalg.det([X[1]-X[0],X[2]-X[0]])/2
                    for z in range(3):
                        p,q=v[z]
                        if 0<=p<K and 0<=q<K:
                            e=X[(z+2)%3]-X[(z+1)%3]; out[p*K+q]+=g@np.array([-e[1],e[0]])/2
        return abs(out).max()
    def pos(s,a,b): return s.B@((np.array([a,b])+s.off[a%K,b%K])/K)
    def corners(s,a,b,t):
        if s.dia[a%K,b%K]: return [[(a,b),(a+1,b),(a+1,b+1)],[(a,b),(a+1,b+1),(a,b+1)]][t]
        return [[(a,b),(a+1,b),(a,b+1)],[(a+1,b),(a+1,b+1),(a,b+1)]][t]
    def grad(s,y):
        a0,b0=np.floor(K*(s.Bi@y)).astype(int)
        for da in (0,-1,1):
            for db in (0,-1,1):
                for t in range(2):
                    key=(a0+da,b0+db,t)
                    if key not in s.tri:
                        v=s.corners(*key); X=[s.pos(*w) for w in v]; f=[.5*x@s.Q@x+s.w[(p%K)*K+q%K] for x,(p,q) in zip(X,v)]
                        E=np.array([X[1]-X[0],X[2]-X[0]]); s.tri[key]=(X[0],np.linalg.inv(E.T),np.linalg.solve(E,[f[1]-f[0],f[2]-f[0]]))
                    o,Ei,g=s.tri[key]; l=Ei@(y-o)
                    if l[0]>=-1e-12 and l[1]>=-1e-12 and l.sum()<=1+1e-12: return g
        raise RuntimeError("no triangle")
def traceless(q): t=rng.uniform(0,np.pi); return q*np.array([[np.cos(t),np.sin(t)],[np.sin(t),-np.cos(t)]])
g1=[Sheet(traceless(.3)).res for _ in range(10)]; g1b=[Sheet(traceless(.3)+.15*np.eye(2)).res for _ in range(10)]
print("G1 direct, from the gradients:",max(Sheet(traceless(.3)).direct() for _ in range(10)),"; tr Q = 0.3:",min(Sheet(traceless(.3)+.15*np.eye(2)).direct() for _ in range(10)))
print("G1 residual, tr Q = 0:",max(g1),"; tr Q = 0.3:",min(g1b))
def means(S):
    M,R=np.eye(2),np.zeros((2,2)); H=[]; 
    for n,s in enumerate(S):
        R=R+s.Q@M
        # zero of det(M+uR) in (0,1]?
        c=[np.linalg.det(R),np.linalg.det(M+R)-np.linalg.det(M)-np.linalg.det(R),np.linalg.det(M)]
        z=[x.real for x in np.roots(c) if abs(x.imag)<1e-12 and 0<x.real<=1]
        H.append((n,M,R,min(z) if z else None))
        if z: return H
        M=M+R
    return H
def trace(S,H,X,u):
    Y=X.copy(); P=np.zeros_like(X)
    for n,M,R,z in H:
        P=P+np.array([S[n].grad(y) for y in Y]); Y=Y+P*(u if n==len(H)-1 else 1)
    return Y
for case in range(3):
    S=[]; H=[]
    while True:
        S.append(Sheet(traceless(rng.uniform(.25,.45)))); H=means(S)
        if H[-1][3]: break
    n,M,R,z=H[-1]; q2=-np.linalg.det(S[0].Q); u=z
    M1=M+u*R; sv=np.linalg.svd(M1); e=sv[0][:,1]; f=sv[0][:,0]; out=[]
    for r in (50,400):
        a=rng.uniform(0,2*np.pi,500); rr=r*np.sqrt(rng.uniform(0,1,500)); X=(rr*np.array([np.cos(a),np.sin(a)])).T
        Y=trace(S,H,X,u); D=Y-X@M1.T; D=D-D.mean(0); out.append((abs(D).max(),np.ptp(Y@e),np.ptp(Y@f)))
    (d1,w1,l1),(d2,w2,l2)=out
    print(f"case {case}: {len(S)} sheets; G2 {d1:.3f} {d2:.3f} ratio {d2/d1:.2f}; G3 width {w1:.2f} {w2:.2f} ratio {w2/w1:.2f}, length {l1:.0f} {l2:.0f} ratio {l2/l1:.2f}; G4 zero at {n+u:.3f} after the first sheet, bound {1/q2:.2f}")
def concave(tr):
    bad=0; late=0
    for _ in range(2000):
        M,R=np.eye(2),np.zeros((2,2)); s=[1.]; q=None; k=0
        while k<200:
            Q=traceless(rng.uniform(0,.5))+tr/2*np.eye(2); q=q or -np.linalg.det(Q); R=R+Q@M; stop=False
            for u in np.linspace(.05,1,20):
                d=np.linalg.det(M+u*R)
                if d<=0: stop=True; break
                s.append(np.sqrt(d))
            if stop: break
            M=M+R; k+=1
        s=np.array(s); bad+=(np.diff(s,2)>1e-12).any(); late+=(tr==0 and k+u-.05>1/q+1e-9)
    return bad,late
print("G4 2000 random successions, not concave / later than the bound:",concave(0.)," G5 control:",concave(.3)[0])
th=np.array([0,1.1,2.3,3.6,5.]); L=np.array([1,1.6,.7,1.3,.9]); C=(L*np.array([np.cos(th),np.sin(th)])).T; m=5
w=np.array([cot(C[(k-1)%m]-C[k],C[(k-1)%m])*-1 for k in range(m)])
def grads(f): return np.array([np.linalg.solve(np.array([C[k],C[(k+1)%m]]),[f[k],f[(k+1)%m]]) for k in range(m)])
def J(f): g=grads(f); return np.array([(g[k]-g[k-1])@np.array([-C[k][1],C[k][0]])/L[k] for k in range(m)])
W=np.array([L@J(e) for e in np.eye(m)]); f=rng.normal(size=m); f=f-W*(W@f)/(W@W)
print("G6 whole star: sum |c|J =",L@J(f),"; circle of radius 0.3: 0.3 sum J =",.3*J(f).sum())
