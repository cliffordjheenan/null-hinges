"""Statement in section 5: third-order responses vanish on classes A, D on the wave; and all order-k^2 equations (three-step edges too) hold."""
import importlib.util,os,io,contextlib
here=os.path.dirname(os.path.abspath(__file__)); sp=importlib.util.spec_from_file_location('ow',os.path.join(here,'code','one-wave.py')); O=importlib.util.module_from_spec(sp)
with contextlib.redirect_stdout(io.StringIO()): sp.loader.exec_module(O)
print('b3 zero on A, C, D:',all(O.O[h][3].zero() for h in O.TR if O.cl(h)!=(1,2)))
eq={S:O.N(0) for S in O.SUB}
for h in O.TR:
    for S,w in zip((h[0],h[1],tuple(sorted(h[0]+h[1]))),O.weights(h)): eq[S]=eq[S]+O.O[h][2]*w
print('all fifteen order-2 equations hold:',all(v.zero() for v in eq.values()))
