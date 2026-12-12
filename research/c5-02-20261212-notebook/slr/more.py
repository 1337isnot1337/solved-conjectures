from tube import *
for N in (66,68,69,70,71,72,74,82,85,86,63,62,61,60,59,73,75,76,77,78,79,87,88,89,90,91,92,93,94,95):
 for T in ('M','V'):
  if T=='V' and N<80 or T=='M'and N>80: continue
  for j in (2,3,4,5,6,7,8,9,10,11,12,14,16,18):
   if j%2 and N%2:continue
   for r in (.6,.82):
    b=mv(N,T,j,r)
    run(f'{N}{T}_{j}_{int(r*100)}',N,b,bud=360)
