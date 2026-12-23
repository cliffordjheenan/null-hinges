from clean import *
mode=sys.argv[1]
if mode=='cross':   # second method, no pinning: on |z|=1 the matrix is Hermitian with 4N exact zeros; a gravity root on the circle shows as one more eigenvalue passing through zero
    sd=int(sys.argv[2]); d=unit([1,-.3,-1.1,.4])
    for e in (.01,.1):
        T=build(4/3,box((2,2,2,2)),e,sd); N=16
        for size in (.1,.4):
            q=size*d; res=[]
            for sg in (1,-1):
                f=sg*size/np.sqrt(12); npos=[]
                for r in (.9,1.1):
                    w=np.linalg.eigvalsh((lambda M:(M+M.conj().T)/2)(sym(T,q+f*r))); o=np.argsort(abs(w)); npos.append(int((w[o[4*N:]]>0).sum())); gap=abs(w[o[4*N]])/max(abs(w[o[4*N-1]]),1e-30)
                res.append((npos[1]-npos[0],f'{gap:.0e}'))
            print('second method, seed',sd,'nudge',e,'|q|',size,': eigenvalues that change sign within 10% of the speed of light, both senses (2 = both polarizations steady), and how cleanly the exact zeros separate:',res,flush=True)
else:
    c=float(sys.argv[2])*4; sd=int(sys.argv[3]); rng=np.random.default_rng(5); Q=[]
    for _ in range(3): v=rng.uniform(-np.pi,np.pi,4); Q.append(v-v.mean())
    for e in (0.,.01,.03,.1):
        T=build(c,box((2,2,2,2)),e,sd); r=[true(T,q) for q in Q]; print(f'nudge changing with time, kappa {c/4:.4f} seed {sd} size {e}: true roots {sorted({len(z) for z,_ in r})}, false matched within {max(f for _,f in r):.0e}; growth',[f'{grow(z).max():.1e}' for z,_ in r],'growing roots',[int((grow(z)>1e-3).sum()) for z,_ in r],flush=True)
