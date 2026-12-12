from pathlib import Path
import json,re,subprocess as sp,collections,sys,os
wd=Path(os.environ['ST'])/sys.argv[1]
def load(n):return json.loads((wd/(n+'.json')).read_text())
p=load('pullRequests');i=load('issues')
c=load('all-comments');close=load('closed');a=load('artifacts')
m,r,_=list(load('refs').values())
prs={x['number']:x for x in p}
oldopen=load('open')
closed={x['number'] for x in close}
def git(*args):return sp.check_output(['git',*args],text=True)
def tree(ref):return {line.split('\t')[1]:line.split()[2] for line in git('ls-tree','-r',ref,'--','results').splitlines() if line.endswith('.md')}
mt=tree(m)
ct=set(x.split('/')[1]for x in mt)
slugs=re.findall(r'\]\(results/([^/]+)/\)',git('show',m+':README.md'))
rows=git('show',m+':README.md').split('## Results\n',1)[1].strip().split('\n\n',1)[0]
print('catalog',len(ct),len(set(slugs)),len(re.findall(r'\]\(results/([^/]+)/\)',rows)))
print('open/closed overlaps',sorted(set(x['number']for x in oldopen)&closed))
cm=collections.Counter()
late=[]
for t in i:
 n=t['number'];comments=t['comments']['nodes']
 recent=' '.join(c['body'] for c in comments[-3:]);together=t['body']+' '+recent
 matches=set(re.findall(r'(?:results|research)/([a-z0-9-]{5,})',together))&ct
 if not matches and not re.search(r'published|on main|closed by|\\bmerged\\b|[Uu]pdate.+[Pp]ublic',recent,re.I):continue
 partial=bool(re.search(r'\bpartial|remains? open|remains? unresolved|open (?:for|target)|[Nn]o (?:general|full)|[Nn]ot (?:a |the )?(?:solution|resolution)|unresolved|[Aa]pproach|[Cc]onditional|[Rr]estricted',recent))
 ext=bool(re.search(r'(?:prior|earlier|external) (?:resolution|proof|disproof|counterexample)|withdraw|[Pp]recedenc|[Ss]uperseded',recent))
 direct=bool(re.search(r'(?:solved|disproved|full (?:answer|proof|resolution|theorem)|resolv(?:es|ed)|final (?:answer|result)|complete (?:solution|written|answer|proof)|earlier resolution|[Pp]revious resolution|[Ee]xternal (?:proof|disproof))',recent.replace('solved-conjectures','').replace('unresolved',''),re.I))
 cm[partial,ext,direct]+=1
 tip=' '.join((comments[-1]['body'] if comments else t['body']).split())[:153]
 if ext or direct or (matches and not partial):late.append([n,partial,ext,direct,t['title'][:51],','.join(matches),tip])
print('matching issues',cm)
with open(wd/'inspect','w') as f:
 for row in late:print(*row,sep='\t',file=f)
groups=collections.defaultdict(list)
for ar in a:groups[ar['f'].split('/')[1]].append(ar)
with open(wd/'newgroups','w') as f:
 for sl,arts in groups.items():
  ms=[s for s in ct if s==sl];ids=set(x for w in arts for x in w['issues'] if x>20);ps=[x['number']for x in p if sl in x['body'] or any('#'+str(v) in x['body'] for v in ids)]
  texts=' '.join(b['first'] for b in arts)
  state=(re.search(r'.{0,26}(?:partial|conditional|general (?:case|statement)|full (?:problem|answer|proof)|open|resolved|resolution|counterexample|proves?|prior proof|not a proof|restricted|source|obstruction).{0,94}',texts,re.I) or [texts[:125]])[0]
  print(sl,int(bool(ms)),','.join(map(str,ps[:4])),','.join(map(str,sorted(ids)[:4])),state,sep='\t',file=f)
with open(wd/'queues','w') as f:
 for x in p:
  n=x['number'];comments=x['comments']['nodes']
  tip=' '.join((comments[-1]['body'] if comments else x['body']).split())
  print(n,x['baseRefName'],x['headRefOid'][:10],x['mergeStateStatus'],x['title'][:58],tip[:124],sep='\t',file=f)
