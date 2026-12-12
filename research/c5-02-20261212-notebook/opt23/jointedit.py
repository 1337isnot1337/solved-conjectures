from pathlib import Path
v=Path('lamopt.py').read_text()
v=v.replace('import lamarg as laa','import lamarg as laa,lamsep')
v=v.replace('B.append(third(eq0)-QGW*B[0])','lcap=QGW*B[0]-third(eq0)')
v=v.replace('ineq.append(remain(sp.eye(DY)))','ineq.extend([lcap,remain(sp.eye(DY))])')
v=v.replace('for n,u,a in laa.basic():','for n,u,a in it.chain(laa.basic(),lamsep.loc(args.fixed)):')
v=v.replace('QGW*rem[ND-DY:].min()','min(0,QGW*rem[ND-DY:].min())')
v=v.replace('x=solver(x)\nif args.reps',"""sep=lamsep.Lambda(args.fixed,mm)
def project(t):
 r=L@(L.T@t)
 r[:D]+=t@x0-r@x0
 return r
if args.reps""")
v=v.replace('if args.reps<1:sys.exit()','if args.reps<1:x=solver(x);sys.exit()')
v=v.replace(' a=[]\n \n note("t4"',' a=[project(z) for z in sep.sep(x)]\n note("t4"')
v=v.replace(' if not a or j%6==1:a.extend(list(cutupdate(x)))',' if not a or j%6==1:a.extend(list(cutupdate(x)))\n if not a and j==0:x=solver(x);continue')
Path('lmjoint.py').write_text(v)

