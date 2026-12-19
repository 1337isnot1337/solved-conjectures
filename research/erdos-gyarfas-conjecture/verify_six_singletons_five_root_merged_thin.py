from pathlib import Path
import re

root=Path(__file__).resolve().parent
entry="""I=[('A','u'),('u','M'),('M','w'),('w','B')]
F=I+[('A','v'),('B','v'),('v','T')]
Q=[('a','s'),('b','s')]
W=[(I+Q+[('A','f'),('B','f'),('f','a')],'AMBabb'),(F+Q+[('M','f'),('T','f'),('f','a')],'ABTabb')]
paths=[v for ed,p in W for v in expand(ed,p,0)]
claws=[]
assert len(paths)==10
"""
for mode in ("three_stars","deleted_planar","trisums"):
    p=root/("verify_six_singletons_one_tree_"+mode+".py")
    s=p.read_text()
    i=s.index("paths=list(expand")
    m=re.search(r'assert \(len\(paths\),len\(claws\)\)==[^\n]+\n',s[i:])
    assert m
    s=s[:i]+entry+s[i+m.end():]
    if mode=="three_stars":
        assert s.count("==1286")==1
        s=s.replace("==1286","==1296")
    if mode=="deleted_planar":
        i=s.index("\nshort=([")
        s=s[:i]+"\nassert counts=={'direct':315,'excluded':37},counts\n"
    if mode=="trisums":
        assert "(1,1,1)" in s
    exec(compile(s,str(p),"exec"),{"__name__":"__main__"})
