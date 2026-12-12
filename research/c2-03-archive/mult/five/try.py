from patterns import *
check([(2,0,3)],ma=9)
check([(0,2,3)],mi=9)
check([(2,0,3)],lo=0,hi=2,ma=9)
check([(0,2,3)],lo=0,hi=2,mi=9)
check([(0,2,3)],lo=0,hi=2,ma=Q(201,100)*x)
