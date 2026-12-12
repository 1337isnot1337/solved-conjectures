import sys,os,difflib,subprocess,re,collections,json
from pathlib import Path
w=Path(os.environ['W'])
sys.path.insert(0,str(w/'repo/scripts'))
from check_readme_verification import cells,parse_results
def git(*a,inp=None):
 return subprocess.check_output(['git',*a],input=inp,text=True)
def read(tree,path):return git("show",tree+":"+path)
def align(original,changed,current,file):
 a,b,c=(i.splitlines(True) for i in [original,changed,current])
 h=[t for t in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes()if t[0]!='equal']
 for op,i,j,k,l in h[::-1]:
  if op=='insert':
   right=next((z for z in range(i,len(a))if a[z].strip()and c.count(a[z])==1 and a.count(a[z])==1),None)
   left=next((z for z in range(i-1,-1,-1)if a[z].strip()and c.count(a[z])==1 and a.count(a[z])==1),None)
   if file=='HISTORY.md':index=1 if b[k].strip()=='' else 2
   elif right is not None and (left is None or right-i<i-left):index=c.index(a[right])-(right-i)
   else:index=c.index(a[left])+(i-left)
  else:
   ids=[z for z in range(len(c)) if c[z:z+j-i]==a[i:j]]
   assert len(ids)==1,(file,op,i,j,k,l,ids,a[i][:160])
   index=ids[0]
  print(file,op,j-i,l-k,index,str(c[index])[:57].strip(),flush=True)
  c[index:index+j-i]=b[k:l]
 assert collections.Counter(c)+collections.Counter(a)==collections.Counter(b)+(collections.Counter(current.splitlines(True)))
 return ''.join(c)
def rank(s):
 slug='gyarfas-nearly-bipartite'
 title='Gyárfás’s nearly bipartite graph conjecture'
 old,=[x for x in s.splitlines(True) if slug in x]
 assert '330 vertices' in old
 s=s.replace(old,'')
 orig=parse_results(s)
 table=s.partition('\n## Results\n')[2].lstrip('\n').split('\n\n')[0]
 rows=[cells(t) for t in table.splitlines()[2:]]
 entries=[r[col:col+2]for col in (0,2)for r in rows if r[col]]
 i=next(i for i,(_,k,_) in enumerate(orig) if k=='erdos-917-critical-graphs')+1
 rank=orig[i-1][0]
 entries.insert(i,[f'**{rank}.** [{title}](results/{slug}/)','⬜'])
 for j,(x,y) in enumerate(entries):
  if j>i and orig[j-1][0]>rank:entries[j][0]=re.sub(r'^\*\*\d+\.',f'**{orig[j-1][0]+1}.',x)
 half=(len(entries)+1)//2
 r=table.splitlines()[:2]
 for j,L in enumerate(entries[:half]):
  R=entries[j+half]if j+half<len(entries)else ['','']
  r.append('| '+' | '.join(L+R)+' |')
 s=s.replace(table,'\n'.join(r))
 new=parse_results(s);assert [z[1:]for z in new if z[1]!=slug]==[z[1:]for z in orig]
 print('rank',i,new[i-1:i+2])
 return s
base=(w/'trialbase').read_text().strip()
os.environ['GIT_INDEX_FILE']=str(w/'rehearsal.index')
for n,slug in zip([1729,1756,1810,1855],['gyarfas-nearly-bipartite','erdos-23-vega','erdos-901-property-b','erdos-1146-expansion']):
 b,h,t,m=(w/f'merge-{n}-refs').read_text().strip().split()
 obj=subprocess.run(['git','merge-tree','--write-tree','--name-only','-z',base,h],text=True,capture_output=True)
 assert obj.returncode in (0,1)
 tree,*paths=obj.stdout.split('\0\0')[0].strip('\0').split('\0')
 print(n,paths)
 git('read-tree',tree)
 for f in paths:
  c=read(base,f)
  text=rank(c)if f=='README.md' and n==1729 else align(read(b,f),read(t,f),c,f)
  oid=git('hash-object','-w','--stdin',inp=text).strip()
  mode=git('ls-tree',base,f).split()[0]
  git('update-index','--add','--cacheinfo',mode,oid,f)
 tree=git('write-tree').strip()
 assert git('rev-parse',tree+':results/'+slug)==git('rev-parse',h+':results/'+slug)
 git('diff','--check',base,tree)
 print('ok',n,tree)
 base=git('commit-tree',tree,'-p',base,'-p',h,'-m','Private index rehearsal '+str(n)).strip()
 git('update-ref','refs/c5/rehearsal/'+str(n),base)
print('combined',base,tree,len(parse_results(read(tree,'README.md'))))
json.loads(read(tree,'site/search-aliases.json'))

