from math import *
w=2.6
for R,P,h in [(.484,.587,.593),(.485,.575,.608),(.486,.57,.62),(.485,.582,.61),(.486,.557,.63),(.487,.552,.635),(.488,.546,.64),(.49,.53,.65),(.490,.50,.68)]:
 F=lambda x:sqrt(2*R**2+P*P-2*R*P*cos(x))
 g=h+w/2
 f=lambda x:w*R*P*sin(x)/F(x)
 nat=R*w*cos(w/4)
 L=2*R*sin(w/4)
 print(R,P,h,'native, L, Fmin,Fmax, slopes, span',*[round(x,6) for x in (nat,L,F(h),F(g),f(h),f(g),.5/min(f(h),f(g)))])
