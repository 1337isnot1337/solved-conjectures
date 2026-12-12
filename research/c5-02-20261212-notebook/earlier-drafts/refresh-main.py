exec(open('../trial.py').read().split('base=(w/')[0])
n=int(sys.argv[1])
slug={1729:'gyarfas-nearly-bipartite',1756:'erdos-23-vega',1810:'erdos-901-property-b',1855:'erdos-1146-expansion'}[n]
b,h,t,m=(w/f'base-refs/merge-{n}-refs').read_text().strip().split()
base=git('rev-parse','origin/main').strip()
prev=git('rev-parse','HEAD').strip()
assert not git('status','--porcelain','--untracked-files=no')
assert git('merge-base',prev,h).strip()==h
assert git('merge-base',base,b).strip()==b
assert not git('diff',b,base,'--','results/'+slug)
obj=subprocess.run(['git','merge-tree','--write-tree','--name-only','-z',base,h],text=True,capture_output=True)
assert obj.returncode in (0,1)
tree,*paths=obj.stdout.split('\0\0')[0].strip('\0').split('\0')
print(n,paths)
os.environ['GIT_INDEX_FILE']=str(w/f'refresh-{n}.index')
git('read-tree',tree)
for f in paths:
 c=read(base,f)
 text=rank(c)if f=='README.md' and n==1729 else align(read(b,f),read(t,f),c,f)
 oid=git('hash-object','-w','--stdin',inp=text).strip()
 mode=git('ls-tree',base,f).split()[0]
 git('update-index','--add','--cacheinfo',mode,oid,f)
tree=git('write-tree').strip()
assert git('rev-parse',tree+':results/'+slug)==git('rev-parse',h+':results/'+slug)
if n==1756:
 f='results/'+slug+'/THREE-COLOUR-AUDIT.md'
 c=read(tree,f);assert c.count('- [Sorbalo')==1
 text=c.replace('- [Sorbalo',"- [Yuanhongde Wang](https://github.com/zianyan233/erdos23-local-balance/tree/363cca5c94ec1877c976f726f7cfc4b5949d27c4) also obtained the weighted result with equal degree to the two other colours at every vertex ([Zenodo](https://doi.org/10.5281/zenodo.25120749), 12 December 2026). The [three-colour theorem here](THREE-COLOURS.md) allows arbitrary imbalance. I found Wang's work in a subsequent search on 12 December."+'\n- [Sorbalo')
 oid=git('hash-object','-w','--stdin',inp=text).strip()
 git('update-index','--add','--cacheinfo','100644',oid,f)
 tree=git('write-tree').strip()
git('diff','--check',base,tree)
assert git('diff','--name-only',b,t)==git('diff','--name-only',base,tree)
print('ok',n,tree,len(parse_results(read(tree,'README.md'))))
json.loads(read(tree,'site/search-aliases.json'))
if n!=1729:assert parse_results(read(base,'README.md'))==parse_results(read(tree,'README.md'))
msg=f'Integrate the {base[:9]} catalogue with the {slug} result'
if n==1756: msg+=' and credit Wang’s locally balanced case'
commit=git('commit-tree',tree,'-p',prev,'-p',base,'-m',msg).strip()
del os.environ['GIT_INDEX_FILE']
print(git('diff','--stat',base,commit))
print(git('merge','--ff-only','--quiet',commit))
