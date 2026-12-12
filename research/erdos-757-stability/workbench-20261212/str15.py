from probe11 import *
for n,m,t,H in cases11():
    if (n,m)!=(15,11) or max(de(H).values())>3:continue
    D=de(H);Z=sorted(v for v,k in D.items() if k==1)
    print('leaves',Z,'cubic',sorted(i for i in D if D[i]==3),'edges',' '.join(''.join('0123456789ABCDE'[i] for i in sorted(e)) for e in sorted(map(tuple,H))))
    for x in Z:
        L=next(e for e in H if x in e)
        K=[e for e in H if not e&L]
        print(' ',[D[v] for v in L],[(len(de(C)),len(C)) for C in co(K)])
