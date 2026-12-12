from fanotype import *
F=fano()+[7]
for v in enum(127):
 for w in [0]+list(enum(127^v)):
  C=covers([f&~v for f in F if not f&w],7,mx=5)
  if len(C):
   print(word(v),word(w)if w else 'none',len(C),' '.join(map(word,C[0])))
