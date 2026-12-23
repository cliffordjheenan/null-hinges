from nudge import *
def pinned(T,q):  # waves of pure sliding that leave the four single edges alone: made by the pinning, not solutions. Linear in z.
    N=T['N']; A=np.zeros((4*N,4*N),complex); B=A.copy(); I={r:i for i,r in enumerate(T['reps'])}
    for i,y in enumerate(T['reps']):
        for t in range(4):
            z=tuple(np.add(y,VEC[t])); j=I[T['lab'](z)]; e=VEC[t]+T['d'][j]-T['d'][i]; A[4*i+t,4*i:4*i+4]+=e; B[4*i+t,4*j:4*j+4]+=e*np.exp(1j*q[t])
    m=np.linalg.eigvals(np.linalg.solve(B,A)); return np.concatenate([m,1/m.conj()])
def true(T,q):
    z=list(roots(T,q)); far=0
    for p in pinned(T,q): i=int(np.argmin(abs(np.array(z)-p))); far=max(far,abs(z.pop(i)-p))
    return np.array(z),far
