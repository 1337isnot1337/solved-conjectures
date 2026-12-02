def digitsets(b, chosen, start):
    yield chosen
    for a in range(start, b):
        new=chosen+(a,)
        if all(2*y % b != (x+z)%b for ix,x in enumerate(new) for z in new[ix:] for y in new if x!=y or z!=y):
            yield from digitsets(b,new,a+1)
def flags(ds,b):
    pos={ (2*u-v)%b for u in ds for v in ds if u>=v }
    missing=set(range(b))-pos
    direct={2*u-v for u in ds for v in ds if u<v}
    return missing, all(r in direct and r-b in direct for r in missing)
for b in range(2,37):
    n=0
    for ds in digitsets(b,(0,),1):
        bad,valid=flags(ds,b)
        if valid and bad:
            print('witness',b,ds,sorted(bad),flush=True)
            exit()
        n+=1
    print(b,n,flush=True)
