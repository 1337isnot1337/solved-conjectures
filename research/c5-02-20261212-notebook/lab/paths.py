from certs import *
import ast
print('checks')
for q,t in ast.literal_eval(open('pool1').read()):
 r=tuple((i,b) for i,h,b in t)
 print(q,' '.join('abcdefghijk'[i]+str(h) for i,h,b in t),r)
 for y,e in enumer(g(q)):
  if y==r:print(' '.join(e))
