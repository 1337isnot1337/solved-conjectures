from pathlib import Path
import subprocess as sp,sys,os,tempfile,difflib
def git(*args,**kw):return sp.check_output(('git',*args),**kw)
def show(rev,file):return git("show",rev+":"+file).splitlines(keepends=True)
base=sys.argv[1]
topic="99ac70f6bb53b91176e69b7e8f7eda7012aaeb8d"
files=git("diff","--name-only",topic+"^",topic).decode().splitlines()
with tempfile.TemporaryDirectory() as temp:
    env=dict(os.environ,GIT_INDEX_FILE=temp+'/index')
    git('read-tree',base,env=env)
    for f in files:
        if f.startswith('docs/research-results/erdos-sauer-multiplicity/'):
            assert not git('ls-tree',base,'--',f)
            blob=git('rev-parse',topic+':'+f).decode().strip()
        else:
            a,b,c=(show(ref,f) for ref in (base,topic+"^",topic))
            if b==a:v=c
            else:
                v=list(a)
                for op,i,j,p,q in reversed(difflib.SequenceMatcher(None,b,c,autojunk=False).get_opcodes()):
                    if op=='equal':continue
                    print(f,op,i,j,p,q)
                    if op=='replace':
                        assert j-i==q-p==a.count(b[i])==1 and 'Erdős–Sauer' in b[i].decode()
                        v[v.index(b[i])]=c[p]
                    else:
                        while i<len(b) and not b[i].strip() and b[i]==c[p]:i+=1;p+=1;q+=1
                        assert op=='insert' and a.count(b[i])==1,(f,b[i][:52])
                        x=v.index(b[i]);v[x:x]=c[p:q]
            blob=git('hash-object','-w','--stdin',input=b''.join(v)).decode().strip()
        git('update-index','--add','--cacheinfo','100644',blob,f,env=env)
    tree=git("write-tree",env=env).decode().strip()
    print(tree)
    print(git("diff","--stat",base,tree).decode())
    assert git("diff","--numstat",base,tree)==git("diff","--numstat",topic+"^",topic)
    if len(sys.argv)>2 and sys.argv[2]=='commit':
        assert git("rev-parse",base)==git("rev-parse","origin/main")
        out=git('commit-tree',tree,'-p',base,'-p',topic,'-m','Refresh the bounded multiplicity theorem on the current catalogue')
        print(out.decode().strip())
