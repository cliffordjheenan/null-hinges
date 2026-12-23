"""Regge's equations on the Kuhn grid from the blocks themselves. No formula of the study is used. Input: squared edge lengths s[S](x). Each block is an affine cell with one flat metric in
grid coordinates. Across a shared wall the transport is 1 + y n (n the wall's covector), the isometry nearest 1; it exists for light-like walls too. Round a triangle the product is
exp(beta *(P^Q)/2), beta = bend/area, smooth through area 0. Equation of an edge: sum over its triangles of beta dD/ds, D = 16 area^2."""
import numpy as np, itertools as I
S=[s for n in range(1,5) for s in I.combinations(range(4),n)]; IX={s:i for i,s in enumerate(S)}
vec=lambda s:np.array([1 if i in s else 0 for i in range(4)])
LEVI=np.zeros((4,)*4)
for p in I.permutations(range(4)): LEVI[p]=np.linalg.det(np.eye(4)[list(p)])
def simplices(tri):  # blocks holding the three corners, as chains of vertices
    out=set(); c=[np.array(t) for t in tri]
    for d in I.product((-1,0,1),repeat=4):
        for p in I.permutations(range(4)):
            ch=[np.array(d)]
            for i in p: ch.append(ch[-1]+np.eye(4,dtype=int)[i])
            st={tuple(int(z) for z in u) for u in ch}
            if all(tuple(int(z) for z in u) in st for u in c): out.add(tuple(tuple(int(z) for z in u) for u in ch))
    return list(out)
def cycle(tri):
    B=simplices(tri); ring=[B[0]]; prev=None
    while True:
        nb=[b for b in B if b!=ring[-1] and len(set(b)&set(ring[-1]))==4 and b!=prev]
        if len(ring)>2 and ring[0] in nb: nb=[b for b in nb if b!=ring[0]] ; 
        nb=[b for b in nb if b not in ring]
        if not nb: break
        prev=ring[-1]; ring.append(nb[0])
    assert len(ring)==len(B) and len(set(ring[0])&set(ring[-1]))==4,(tri,len(ring),len(B)); return ring
HINGES=[]
for P in S:
    for Q in S:
        if not set(P)&set(Q): HINGES.append((P,Q,cycle([(0,0,0,0),tuple(vec(P)),tuple(vec(P)+vec(Q))])))
def metric(ch,s):  # s(S,x) squared length of the edge S at x. chain steps u1..u4 are unit steps
    st=[tuple(np.nonzero(np.array(ch[i+1])-np.array(ch[i]))[0])[0] for i in range(4)]
    L=lambda i,j:s(tuple(sorted(st[i:j])),ch[i])
    g=np.zeros((4,4)+np.shape(L(0,1)),complex)
    for i in range(4):
        g[st[i],st[i]]=L(i,i+1)
        for j in range(i+1,4): g[st[i],st[j]]=g[st[j],st[i]]=(L(i,j+1)-L(i+1,j+1)-L(i,j)+(L(i+1,j) if j>i+1 else 0))/2
    return np.moveaxis(g,(0,1),(-2,-1))
def wall(a,b):  # covector killing the shared wall
    c=[np.array(u) for u in sorted(set(a)&set(b))]; n=np.einsum('abcd,b,c,d->a',LEVI,c[1]-c[0],c[2]-c[0],c[3]-c[0]); return n
def step(g,h,n):  # isometry (R^4,g)->(R^4,h), 1 on the wall n=0: M = 1 + y n
    m=n/(n@n); D=h-g; p=np.einsum('...ab,b->...a',D,m); p=p-n*(np.einsum('...a,a->...',p,m)/2)[...,None]   # D = n p + p n
    Hi=np.linalg.inv(h); pp=np.einsum('...a,...ab,...b->...',p,Hi,p); pn=np.einsum('...a,...ab,b->...',p,Hi,n); nn=np.einsum('a,...ab,b->...',n,Hi,n)
    # nn l^2 + 2(1-pn) l + pp = 0, the root that vanishes with p
    B=1-pn; l=-pp/(B+np.sqrt(B*B-nn*pp)); y=np.einsum('...ab,...b->...a',Hi,-p+l[...,None]*n); return np.eye(4)+y[...,:,None]*n
def beta(P,Q,ring,s,base):
    sh=lambda S_,x:s(S_,tuple(np.array(x)+np.array(base)))
    G=[metric(c,sh) for c in ring]; M=np.eye(4)
    for i in range(len(ring)):
        j=(i+1)%len(ring); M=step(G[i],G[j],wall(ring[i],ring[j]))@M
    A=G[0]@M; A=(A-np.swapaxes(A,-1,-2))/2; B=np.einsum('abcd,c,d->ab',LEVI,vec(P),vec(Q))/2
    # orientation of the ring about the hinge
    c0=np.mean(ring[0],0); c1=np.mean(ring[1],0); sg=np.sign(np.linalg.det([vec(P),vec(Q),c0,c1]))
    w=np.sqrt(-np.linalg.det(G[0]).astype(complex)); m=np.einsum('...ab,ab->...',A,B)/np.einsum('ab,ab',B,B)/w*sg
    p,q,r=(sh(P,(0,0,0,0)),sh(Q,tuple(vec(P))),sh(tuple(sorted(P+Q)),(0,0,0,0))); D=4*p*q-(p+q-r)**2
    z2=m*m*D/16; z=np.sqrt(z2+0j); f=np.where(abs(z)<1e-4,1-z2/6+3*z2*z2/40,np.arcsinh(z)/np.where(z==0,1,z))   # m = sinh(beta A)/A
    err=abs(np.einsum('...ab,b->...a',M,vec(P).astype(complex))-vec(P)).max(); return m*f,(p,q,r),err
def equations(s,want=S):
    """left sides at the edges based at the origin"""
    out={e:0 for e in want}; worst=0
    for P,Q,ring in HINGES:
        R=tuple(sorted(P+Q))
        for e,off in ((P,0*vec(P)),(Q,-vec(P)),(R,0*vec(P))):
            if e not in out: continue
            b,(p,q,r),er=beta(P,Q,ring,s,off); worst=max(worst,er)
            out[e]=out[e]+b*(2*(q+r-p) if e is P else 2*(p+r-q) if e is Q else 2*(p+q-r))
    return np.array([out[e] for e in want]),worst
def flat(kap):
    g=-kap*np.ones((4,4))+np.eye(4); return g,{e:vec(e)@g@vec(e) for e in S}
def hessian(kap,k,eps=1e-4):
    g,L=flat(kap); H=[]
    for a in S:
        r=[]
        for t in (eps,-eps): r.append(equations(lambda e,x:L[e]+(t*np.exp(1j*np.dot(k,np.array(x)+vec(e)/2)) if e==a else 0))[0])
        H.append((r[0]-r[1])/(2*eps))
    H=np.array(H).T; return np.array([np.exp(-1j*np.dot(k,vec(e)/2)) for e in S])[:,None]*H
