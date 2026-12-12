from pathlib import Path
def read(x):return Path('../../star',x).read_text()
def w(n,s):Path(n).write_text(s)
s=read('enum.cpp').replace('if(find(u.begin(),u.end(),v^4096)!=u.end()){fprintf(ext," -1");continue;}','')
assert '^4096' not in s
w("enum.cpp",s)
s=read("gram.cpp").replace('if(find(u.begin(),u.end(),v^4096)!=u.end()){known[key]=-1;return -1;}','')
w("gram.cpp",s)
w("tab.py",read("tab.py").replace('3 if a else 1','(4 if a!=b else 3)if a else 1'))
w("g.py",read("g.py"))
w("l.py",read("l.py"))

