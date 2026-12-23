"""Do the closure rules alone force (20)? Unknown constant bends of every crossing hinge type and every sheet hinge, first order off k0, no wave used, covariance under the turn (factor wbar) only. Expect: all solutions obey (20) and P|Q = Q|P. NULL: without the covariance."""
import numpy as np, itertools as I
S=[s for n in range(1,5) for s in I.combinations(range(4),n)]; v=lambda s:np.array([1. if i in s else 0 for i in range(4)]); H=[(P,Q) for P in S for Q in S if not set(P)&set(Q)]
w=np.exp(2j*np.pi/3); q=.9; cyc={0:1,1:2,2:0,3:3}; rot=lambda s:tuple(sorted(cyc[i] for i in s)); d=np.array([1,w,w*w,0]); N=len(H); ix={h:i for i,h in enumerate(H)}
null=[h for h in H if 3 not in h[0]+h[1] and len(h[0]+h[1])==3]   # the wave's own bends sit here: mu_h (1 + i eps d.x), mu known up to one number per hinge
def rows(cov,mu):   # unknowns: N bends, plus mu for the null hinges
    A=[]
    for e in S:
        T=np.zeros((4,N+6),complex); T0=np.zeros((4,N+6),complex)
        for P,Q in H:
            R=tuple(sorted(P+Q))
            for role,x,t in((P,0*v(P),v(R)),(Q,-v(P),-v(P)),(R,0*v(P),v(P))):
                if role==e:
                    c=x+v(R)/2; ph=np.exp(1j*q*c[3]); T[:,ix[P,Q]]+=ph*t
                    if (P,Q) in null: T[:,N+null.index((P,Q))]+=1j*(d@c)*ph*t; T0[:,N+null.index((P,Q))]+=ph*t
        B=np.linalg.svd(v(e)[None])[2][1:]; A+=[B@T,B@T0]
    if cov:
        for h in H:
            r=np.zeros(N+6,complex); r[ix[rot(h[0]),rot(h[1])]]+=1; r[ix[h]]-=np.conj(w); A.append(r[None])
        for j,h in enumerate(null): r=np.zeros(N+6,complex); r[N+null.index((rot(h[0]),rot(h[1])))]+=1; r[N+j]-=w; A.append(r[None])
    return np.vstack(A)
for cov in(1,0):
    u,sv,vh=np.linalg.svd(rows(cov,1)); K=vh[(sv>1e-10).sum():].conj()
    g=lambda P,Q:K[:,ix[P,Q]]; A,B,M_,N_,p,p2=g((0,),(3,)),g((1,2),(3,)),g((0,),(1,2,3)),g((1,2),(0,3)),g((0,),(1,3)),g((0,),(2,3))
    print('with the turn' if cov else 'NULL, no turn','free numbers',len(K),'| p_ab=p_ac %.0e'%abs(p-p2).max(),'| M=-A-2p %.0e N=A+p %.0e B=-A-p %.0e'%(abs(M_+A+2*p).max(),abs(N_-A-p).max(),abs(B+A+p).max()),'| reverse equal %.0e'%max(abs(g(P,Q)-g(Q,P)).max() for P,Q in H if 3 in P+Q),'| largest p %.2f'%abs(p).max())
