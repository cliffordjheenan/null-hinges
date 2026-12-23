from clean import *; import time
mode=sys.argv[1]
if mode=='zone':
    c=float(sys.argv[2])*4; sd=int(sys.argv[3]); cell=static((2,2,2)); rng=np.random.default_rng(5); Q=[]
    for _ in range(12): v=rng.uniform(-np.pi,np.pi,4); Q.append(v-v.mean())
    for e in ((.001,) if abs(c-4/3)<.01 else (0.,))+(.01,.03,.1):
        T=build(c,cell,e,sd); r=[true(T,q) for q in Q]; g=[grow(z).max() for z,_ in r]
        print(f'kappa {c/4:.4f} seed {sd} nudge {e}: true roots {sorted({len(z) for z,_ in r})}, false ones matched within {max(f for _,f in r):.0e}; waves growing >1e-3: {sum(a>1e-3 for a in g)} of {len(g)}; most {max(g):.4f}; middle {np.median(g):.1e}',flush=True)
else:
    M=(2,2,2,2); sd=int(sys.argv[2])
    for e in (.01,.05,.1):
        T=build(4/3,box(M),e,sd); out=[]
        for size in (.1,.4):
            q=size*unit([1,-.3,-1.1,.4]); z,f=true(T,q); w=0;o=0
            for sg in (1,-1): p=np.exp(1j*sg*size/np.sqrt(12)); i=np.argsort(abs(z-p))[:2]; w=max(w,grow(z[i]).max()); o=max(o,abs(z[i]-p).max())
            out.append(f'|q| {size}: gravity {w:.0e} (off {o:.0e}), any {grow(z).max():.3f}, count {len(z)}')
        print('nudge changing with time, seed',sd,'size',e,'|',' ; '.join(out),flush=True)
