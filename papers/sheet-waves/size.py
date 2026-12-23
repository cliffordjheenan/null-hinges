"""Even sheets: h_n = sigma_n^2 * (shape of determinant 1). Claim: sigma_{n+1} t_n + sigma_{n-1} t_{n-1} = 4 sigma_n, t_n = sqrt(tr(h^-1 h')+2) of the shapes: sizes follow from any shapes. Lengths between sheets from positions
in flat slabs. Test all 15 full equations."""
from blocks import *
g,L=flat(1/3); r=np.sqrt(2/3); c=r*np.array([[np.cos(t),np.sin(t)] for t in 2*np.pi*np.arange(3)/3])
def sq(M): d=np.sqrt(np.linalg.det(M)); return (M+d*np.eye(2))/np.sqrt(np.trace(M)+2*d)
for seed,amp in ((1,.1),(2,.3),(3,.6),(4,.35)):
    rng=np.random.default_rng(seed); N=8; sh=[]
    for n in range(N): A=amp*rng.normal(size=3)/2; H=np.array([[A[0],A[1]],[A[1],-A[0]]]); w,v=np.linalg.eigh(H); sh.append(v@np.diag(np.exp(w))@v.T)
    t=[np.trace(sq(np.linalg.inv(sh[n])@sh[n+1])) for n in range(N-1)]; s=[1.,1.]
    for n in range(1,N-1): s.append((4*s[n]-s[n-1]*t[n-1])/t[n])
    h=[s[n]**2*sh[n] for n in range(N)]
    def f(S_,x):
        n=x[3]; n=min(max(n,0),N-1); d=sum((c[i] for i in S_ if i<3),np.zeros(2)); 
        if 3 not in S_: return np.array(d@h[n]@d+0j)
        m=min(n+1,N-1); X=sq(np.linalg.inv(h[n])@h[m]); P0=np.eye(2); K=h[n]@(X-np.eye(2))   # lower point c=0, upper point c=d: y'=P' d, v'-v = d.S'd/2 + flat part
        S1=X.T@K if False else X.T@h[n]@(X-np.eye(2)); S1=(S1+S1.T)/2; dv=.5*d@S1@d+(len(S_)-1-1)/3
        return np.array(d@h[m]@d-2*dv+0j)
    res=[abs(equations(lambda S_,x,n=n:f(S_,(x[0],x[1],x[2],x[3]+n)))[0]).max() for n in range(2,N-2)]
    print(f'shapes change by e^{amp}: sizes',np.round(s,3),' largest left side, all 15, inner sheets: %.0e'%max(res))
