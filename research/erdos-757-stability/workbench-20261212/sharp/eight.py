from delta import *
H=tuple(sum(1<<((i+r)%8) for r in [0,1,3]) for i in range(8))
print(covers(H)[0],F(H),twinF(H))
for f,g in combinations(H,2):
 if f&g:continue
 L=tuple(e for e in H if e!=f and e!=g)
 print(label(f),label(g),F(L),twinF(L))
