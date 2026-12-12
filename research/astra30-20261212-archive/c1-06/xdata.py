from xconfig import *
def evalg(E):
 V=set(sum(([x,y] for x,y in E),[]))
 N={v:{x for x,y in E if y==v}|{y for x,y in E if x==v} for v in V}
 R=[{v:{v} for v in V}]
 for j in range(5):R.append({v:set().union(*(N[x] for x in R[-1][v])) for v in V})
 assert not any(v in R[5][v] for v in V)
 far=[(e,f) for e in E for f in E if not set(f)&(R[2][e[0]]|R[2][e[1]])]
 same=sorted((x,y) for x in V for y in V if x<y and x not in R[5][y])
 print(len(V),len(E),far[:3],same,[(x,len(y)) for x,y in N.items()])
evalg(Xcase())
