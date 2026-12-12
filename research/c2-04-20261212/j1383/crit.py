from nlinks import *
def seq(x):return [x[i] for i in range(len(x))]
for t in ([4,3,1,1,3,4],[3,3,3,2,1,1],[3,3,3,2,1,0],[3,3,3,2,2,2],[3,2,2,3,2,3],[3,2,1,3,2,3],[3,2,0,3,2,3],[3,2,3,3,2,3]):
 v=enumerate_links(4,[0]*4,t)
 print(tuple(t),len(v),fmt(next(iter(v))) if v else '',flush=True)
