from seven import *
for d0 in range(1,6):
 print('d',d0,lp(lambda h,x,t,y:int(t+y==0 and 6-h+x<=d0),d0==2),flush=True)
for h0 in range(2,6):
 print('h',h0,lp(lambda h,x,t,y:int(t+y==0 and h>=h0),h0==3),flush=True)
 # any high h to be expected
for a in (1,2,3,4):
 print('min conditioned d',a,lp(lambda h,x,t,y:int(t+y==0 and 6-h+x<=a and h>=3)),flush=True)
