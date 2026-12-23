"""The key step, with a null test. s~ Phi'(k0)[d] s from the block program at 1/3; F near a threefold axis from the FULL action at other kappa: the zero there must be simple (else the argument proves nothing)."""
import sys,os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import numpy as np
from blocks import S,vec,hessian
def E(kap,z,zt,q=.12):   # split of one wave: k = chi chit, m = chi psit, both null; stationary action over k^4, from the full matrix at two sizes
    gi=np.linalg.inv(np.eye(4)-kap*np.ones((4,4))); 
    n=np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2; one=np.ones(4)/2; tn=np.sqrt(complex(1/(4*kap-1)))   # g^-1(one,one) = -1/(4kap-1)
    cov=lambda chi,xi:(lambda t,x,y,w:x*n[0]+y*n[1]+w*n[2]+t/tn*one)(chi[0]*xi[0]+chi[1]*xi[1],chi[0]*xi[1]+chi[1]*xi[0],1j*(chi[0]*xi[1]-chi[1]*xi[0]),chi[0]*xi[0]-chi[1]*xi[1])
    chi=np.array([1,z]); k=cov(chi,np.array([1,zt])); m=cov(chi,np.array([-.4,1.])); assert max(abs(k@gi@k),abs(k@gi@m),abs(m@gi@m))<1e-12
    nrm=(1*1.-zt*-.4)**4; s0=np.array([(m@vec(e))**2 for e in S]); out=[]
    for t in(q,q/2):
        H=hessian(kap,t*k); u,sv,vh=np.linalg.svd(H); rk=5; 
        H0=hessian(kap,0*k); u0,sv0,vh0=np.linalg.svd(H0); B=vh0[:5].conj().T   # directions the zero-order matrix sees
        x=-np.linalg.solve(B.T@H@B,B.T@H@s0); s=s0+B@x; out.append(s@H@s/t**4/nrm)
    return (4*out[1]-out[0])/3
r3=np.sqrt(3); zs=(r3-1)/np.sqrt(2)*np.exp(1j*np.pi/4)
job=sys.argv[1]
if job=='F':
    kap=float(eval(sys.argv[2])); Q=lambda z:1+14*z**4+z**8; Q2=lambda z:1-14*z**4+z**8
    for h in(-1,1):
        for z in (zs,zs*np.exp(1j*np.pi/4),0.3+.2j):
            z=z if h==1 else z.conjugate() if isinstance(z,complex) else z
        break
    for z in(0.,.3+.2j,-.5+.4j,.2-.7j): print(f'kappa {kap:.4f} z {z}: E {E(kap,z,.35-.2j):.5f}  with another ray {E(kap,z,-.6+.1j):.5f}')
    roots=np.roots([1,0,0,0,-14,0,0,0,1]),np.roots([1,0,0,0,14,0,0,0,1])
    for nme,R in zip(('1-14z^4+z^8','1+14z^4+z^8'),roots):
        z0=R[np.argmin(abs(abs(R)-.5))]; print('  at a root of',nme,['%.4f'%abs(E(kap,z0+e,.35-.2j)) for e in(0,.02,.04)])
