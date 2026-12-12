from patterns import *
for slope in [Q(1,3),Q(1,2),Q(1,4),Q(3,4)]:
 B=2-slope*x;D=3+(2*slope-Q(99,100))*x
 for mode in range(3):
  check([(B if not mode else 0,B if mode else 0,D)],hi=Q(201,100),ma=11-B if not mode else (11 if mode==1 else Q(201,100)*x),mi=11-B if mode==1 else 0)
