from strob import *
import sys
s=Trial(slopes([0,.56,.76,.9,1.]))
for box in eval(sys.argv[1]):
 ok,data=s.run(box)
 print('res',box,ok,np.round(data,5),flush=True)
