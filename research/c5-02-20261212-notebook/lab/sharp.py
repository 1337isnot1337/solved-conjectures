from functools import cache
def build(second,cols,missing):
    E=[]
    V={(i,j) for i in range(1,6) for j in cols}
    for i,j in list(V):
        for u,hor in [((i+1,j),False),((i,j+1),True)]:
            if u not in V:continue
            if hor==second:
                m=(i,j,0)
                if (i,j) not in missing:
                    V.add(m)
                    E.extend([((i,j),m),(m,u)])
            else:E.append(((i,j),u))
        if i==1 and (5,6-j) in V:E.append(((i,j),(5,6-j)))
    return sorted(V),E
def verify(second,cols,missing):
    V,E=build(second,cols,missing)
    G=[0]*len(V)
    for a,b in E:
        x,y=V.index(a),V.index(b)
        G[x]|=1<<y
        G[y]|=1<<x
    @cache
    def independent(mask):
        if not mask:return 0
        v=mask&-mask
        i=v.bit_length()-1
        return max(independent(mask^v),1+independent((mask^v)&~G[i]))
    print("second coordinate subdivided?",second,"order",len(V),"edges",len(E),"alpha",independent((1<<len(V))-1), "sets",independent.cache_info().currsize)
verify(True,range(1,6),{(1,1),(2,1),(3,1),(4,1),(5,2)})
verify(False,range(2,5),{(1,3)})
