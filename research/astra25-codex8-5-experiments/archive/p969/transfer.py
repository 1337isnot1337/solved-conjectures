import pathlib,subprocess,sys,tempfile,os
def git(*args,**kw):return subprocess.check_output(("git",*args),**kw)
def show(ref,file):return git("show",ref+":"+file).splitlines(keepends=True)
base=sys.argv[1]
topic="edd44e7ca"
trial=subprocess.run(["git","merge-tree","--write-tree",base,topic],capture_output=True)
assert trial.returncode==1
tree=trial.stdout.decode().splitlines()[0]
files=['CONTENTS.md','docs/lean-status.md']
assert sorted(set(a.split('\t')[-1] for a in trial.stdout.decode().splitlines() if a.startswith("100644")))==files
with tempfile.TemporaryDirectory() as d:
    env=dict(os.environ,GIT_INDEX_FILE=d+'/index')
    git('read-tree',tree,env=env)
    for f in files:
        a,b,c=map(lambda ref:show(ref,f),[base,topic+"^",topic])
        diff=[s for s in b if s not in c]
        new=[s for s in c if s not in b]
        assert len(diff)==len(new)==a.count(diff[0])==1 and b'one-third pinned-distance' in diff[0]
        a[a.index(diff[0])]=new[0]
        blob=git('hash-object','-w','--stdin',input=b''.join(a)).decode().strip()
        git('update-index','--add','--cacheinfo','100644',blob,f,env=env)
    result=git('write-tree',env=env).decode().strip()
    print(result)
    print(git("diff","--stat",base,result).decode())
