from collect import *
L=pickle.load(open("cases","rb"))
def match(E):
    if not E: yield ();return
    e=next(iter(E))
    for f in E-{e}:
        if e&f:
            for M in match(E-{e,f}):yield tuple(e&f)+M
def show(X):return ' '.join('.'.join(map(str,sorted(e))) for e in sorted(X,key=lambda e:sorted(e)))
def scores(L):
    st=Counter(); rst=Counter(); bad={}
    for n,t,H,I,K,A,C in L:
        m=len(H)
        d=de(H)
        for P in match(C):
            wd={x:(i,len(k),f)for i,k in enumerate(K) for x,f in de(k).items()}
            perf=0
            for x in I:
                S=[e-{x}for e in H if x in e]
                marks=[''.join(sorted('p' if y in P else 'w' if y in wd and wd[y][1]==1 else 'd' if y in wd and wd[y][2]==2 else 's' if y in wd else '-' for y in e)) for e in S]
                score=sum(2-z.count('-') for z in marks)
                key=tuple(sorted(marks))
                st[key]+=1;perf+=score
                if score>4 and not key in bad:bad[key]=(x,S,P,I,K,A,C)
            deltap=4*len(I)-perf
            rst[deltap]+=1
    print('by stars',st);print('sum',rst)
    for key,(x,S,P,I,K,A,C) in bad.items():print(key,x,show(S),I,'p',P,'D',';'.join(map(show,K)),'A',show(A),'C',show(C))
if __name__=='__main__': scores(L)
