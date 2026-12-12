from gmcheck import *
with open('g4data','w') as o:
 for omit,num,r in opts(L=.458):
  print('    '+str(tuple(sorted(omit)))+': (',file=o)
  for c,S in enumerate(Cs):
   print('        ('+', '.join(map(str,[num[i,c] for i in S if i not in P+[15]]))+'),',file=o)
  print('    ),',file=o)
