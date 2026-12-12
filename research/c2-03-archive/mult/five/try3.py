from patterns import *
for B,H in [(2,1),(2-x*Q(1,4),1-x*Q(1,8)),(2-x*Q(1,4),Q(3,2)-x*Q(3,8)),(2,2-x*Q(3,5)),(Q(8,3)-x*Q(1,3),Q(4,3)-x*Q(1,3))]:
 D=7-x*Q(99,100)-B-H
 for mode in [2,0]:
  check([(B if not mode else 0,B if mode else 0,D)],hi=Q(201,100),ma=11-B if not mode else Q(201,100)*x)
