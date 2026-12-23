"""Linearized Regge equations about FLAT space cut by a Kuhn lattice whose vertices are moved (x -> x + eps*r(label)); metric g = I - (c/4) 11^T. Nudge repeats over a cell given by a label function.
Second variation at zero bend: sum over triangles of dA/ds (x) d(bend)/ds. In one simplex, G_ij = <dl_i,dl_j>; dG_ij = 1/2 sum_ab ds_ab (G_ia G_jb + G_ib G_ja); d(angle) = [dG_ij - G_ij/2 (dG_ii/G_ii + dG_jj/G_jj)]/sqrt(G_ii G_jj - G_ij^2)."""
import numpy as np, itertools, sys
SUB=[t for r in range(1,5) for t in itertools.combinations(range(4),r)]; VEC=np.array([[int(i in S) for i in range(4)] for S in SUB]); TY={tuple(v):k for k,v in enumerate(VEC)}
PERM=list(itertools.permutations(range(4))); PAIR=list(itertools.combinations(range(5),2))
def static(M): # repeats along 1111, so the nudge does not change with time
    reps=[(a,b,d,0) for a in range(M[0]) for b in range(M[1]) for d in range(M[2])]
    return reps,(lambda x:((x[0]-x[3])%M[0],(x[1]-x[3])%M[1],(x[2]-x[3])%M[2],0))
def box(M): return list(itertools.product(*map(range,M))),(lambda x:tuple(int(a)%m for a,m in zip(x,M)))
def build(c,cell,eps,seed):
    reps,lab=cell; idx={r:i for i,r in enumerate(reps)}; rng=np.random.default_rng(seed); d=eps*rng.uniform(-1,1,(len(reps),4)); g=np.eye(4)-c/4; gi=np.linalg.inv(g)
    pos=lambda x:np.array(x,float)+d[idx[lab(x)]]; H={}; flip=0
    for y in reps:
        for p in PERM:
            v=[tuple(y)]
            for a in p: w=list(v[-1]); w[a]+=1; v.append(tuple(w))
            X=np.array([np.append(pos(x),1) for x in v]); det=np.linalg.det(X); flip+=(det*np.linalg.det(np.array([np.append(x,1) for x in v],float))<=0)
            L=np.linalg.inv(X)[:4,:].T; G=L@gi@L.T; vol=abs(det)
            for i,j in PAIR:
                tri=[v[k] for k in range(5) if k not in(i,j)]; b0=tri[0]; r=reps[idx[lab(b0)]]; sh=tuple(np.subtract(r,b0)); key=(r,tuple(np.subtract(tri[1],b0)),tuple(np.subtract(tri[2],b0))); h=H.setdefault(key,{})
                for a,b in PAIR:
                    dg=lambda m,n:.5*(G[m,a]*G[n,b]+G[m,b]*G[n,a])
                    e=(tuple(np.add(v[a],sh)),TY[tuple(np.subtract(v[b],v[a]))]); h[e]=h.get(e,0)+vol*(dg(i,j)-G[i,j]/2*(dg(i,i)/G[i,i]+dg(j,j)/G[j,j]))
    out={}
    for (r,t1,t2),h in H.items():
        P=[r,tuple(np.add(r,t1)),tuple(np.add(r,t2))]; E=[(0,1),(1,2),(0,2)]; s=[(lambda u:u@g@u)(pos(P[b])-pos(P[a])) for a,b in E]; A=2*(s[0]*s[1]+s[1]*s[2]+s[2]*s[0])-s[0]**2-s[1]**2-s[2]**2
        for k,(a,b) in enumerate(E):
            da=2*(sum(s)-2*s[k])/A; x=P[a]; ta=TY[tuple(np.subtract(P[b],P[a]))]
            for (y,tb),val in h.items():
                ky=(idx[lab(x)]*15+ta,idx[lab(y)]*15+tb,tuple(np.subtract(y,x))); out[ky]=out.get(ky,0)+da*val
    ks=list(out); return dict(N=len(reps),a=np.array([k[0] for k in ks]),b=np.array([k[1] for k in ks]),s=np.array([k[2] for k in ks],float),v=np.array([out[k] for k in ks]),flip=flip,c=c,reps=reps,lab=lab,d=d)
def sym(T,K): n=15*T['N']; M=np.zeros((n,n),complex); np.add.at(M,(T['a'],T['b']),T['v']*np.exp(1j*T['s']@np.asarray(K))); return M
def checks(T):   # symmetric, and sliding any vertex costs nothing
    K=np.array([.7,-.4,1.1,.2]); M=sym(T,K); g=np.eye(4)-T['c']/4; w=0
    for r in T['reps']:
        for m in range(4):
            u=np.zeros(len(M),complex)
            for i,y in enumerate(T['reps']):
                for t in range(15):
                    z=tuple(np.add(y,VEC[t])); e=np.array(z,float)+T['d'][T['reps'].index(T['lab'](z))]-np.array(y,float)-T['d'][i]
                    if T['lab'](z)==r: u[15*i+t]+=2*(g@e)[m]*np.exp(1j*K@VEC[t])
                    if y==r: u[15*i+t]-=2*(g@e)[m]
            w=max(w,abs(M@u).max())
    return abs(M-M.conj().T).max(),w,abs(M).max()
def roots(T,q,sig=.93*np.exp(.4j)):
    import scipy.linalg as sl
    n=15*T['N']; keep=np.array([i for i in range(n) if i%15>3]); m=T['s'].sum(1).astype(int); lo,hi=m.min(),m.max(); C=[]
    ph=T['v']*np.exp(1j*T['s']@np.asarray(q))
    for p in range(lo,hi+1): M=np.zeros((n,n),complex); f=m==p; np.add.at(M,(T['a'][f],T['b'][f]),ph[f]); C.append(M[np.ix_(keep,keep)])
    k=len(keep); D=len(C)-1; A=np.zeros((k*D,k*D),complex); B=np.eye(k*D,dtype=complex)
    for j in range(D-1): A[j*k:(j+1)*k,(j+1)*k:(j+2)*k]=np.eye(k)
    for j in range(D): A[(D-1)*k:,j*k:(j+1)*k]=-C[j]
    B[(D-1)*k:,(D-1)*k:]=C[D]; mu=np.linalg.eigvals(np.linalg.solve(A-sig*B,B)); z=sig+1/mu[abs(mu)>1e-9]; return z[(abs(z)>1e-3)&(abs(z)<1e3)]
grow=lambda z:np.maximum(abs(z),1/abs(z))-1
unit=lambda d:np.array(d,float)/np.linalg.norm(d)
