exec(open('highst.py').read().split("if __name__")[0].replace("def test(l,h,s=.75):","def tt(l,h,s=.75,g=.75,G=.76):").replace("lower=[(s+(k-1)*a)/k for k in (1,2,3)]","lower=[g]+[max(g,(s+(k-1)*a-G)/(k-1)) for k in (2,3,4)]").replace(" def bounds(p):"," M=min(M,max((1+sum(p/(4*p-1-h) for p in b))/(7+sum(1/(4*p-1-h) for p in b)) for b in [lower,[A]*4]))\n def bounds(p):"))
def test(l,h,s=.75):return min((*tt(l,h,s,u/100,(u+1)/100),u) for u in range(round(s*100),100))
if __name__=='__main__':
 for k in range(50,131,5):print(k,min(test(j/100,j/100+.01) for j in range(k,k+5)))
