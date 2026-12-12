from start import *
work=prep(1195,1205)
for m in (1200,):
 for D,Y in [(0,54375),(0,90000),(8500,100000)]:
  box=(m,m,D,D,Y,Y)
  prices(work,box,1)
  mass(work,box)
