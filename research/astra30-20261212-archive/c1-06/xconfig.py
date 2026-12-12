from ears import *
from noncore import noncore
def Xcase(same=True):
 E=C+path(0,7,8,3)+path(1,9,10,4)+path(2,11,12,5)+path(7,13,11)+[(10,13)]+path(8,14,12)
 if same:E+=[(9,14)]
 else:E+=path(1,15,16,4)+[(15,14)]
 return E
if __name__=='__main__':
 for w in [True,False]:
    E=Xcase(w)
    test(E,15 if w else 17,[(x,x) for x in range(15 if w else 17)])
