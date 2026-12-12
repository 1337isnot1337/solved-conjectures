from itertools import combinations,product
D=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,-1,0),(1,1,0,-1),(1,0,1,-1),(0,1,1,-1)]
def support():
 for C in combinations(range(8),5):
    H=set()
    for B in combinations(C,4):
      for y in product([-1,1],repeat=3):
        s=tuple(sum(D[i][j]*t for i,t in zip(B,(1,)+y))for j in range(4))
        if next((t for t in s if t),0)<0:s=tuple(-t for t in s)
        H.add(s)
    if (0,0,0,0) not in H:yield C,H
if __name__=='__main__':
 print('formal',len(list(support())))
 print(' '.join(''.join('abcdUVWX'[i] for i in a) for a,b in support()))
