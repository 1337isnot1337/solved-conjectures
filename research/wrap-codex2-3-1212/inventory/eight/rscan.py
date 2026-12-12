from pathlib import Path
import re,subprocess as sp,json,collections,os,sys
st=Path(os.environ['ST']);d=st/sys.argv[1]
def run(*args):return sp.check_output(args).decode().strip()
def rev(b):return run('git','rev-parse',b)
def tree(b):return {x.split('\t')[1]:x.split()[2] for x in run('git','ls-tree','-r',b,'--','results','research','docs').splitlines() if x.endswith('.md')}
def get(f):return json.load(open(d/(f+'.json')))
def write(f,o):json.dump(o,open(d/(f+'.json'),'w'))
if (d/'refs.json').exists():m,r,p=list(get('refs').values())
else:m,r,p=[rev(b) for b in ['origin/main','origin/research','refs/astra/1695-pre']]
if len(sys.argv)>2:pm,pr=list(json.load(open(st/sys.argv[2]/'refs.json')).values())[:2]
else:pm,pr=['080f6dbb8','554849a04']
print('refs',m,r,p,flush=True)
out=get('artifacts')
if (d/'pullRequests.json').exists():
 ol=get('issues');pls=get('pullRequests')
else:
 a=get('open');pls=[o for o in a if 'pull_request' in o];ol=[o for o in a if 'pull_request' not in o]
pi=collections.defaultdict(set);info={}
for x in pls:
 ptext=str((x['title'],x['body'],x.get('comments'),x.get('reviews')))
 for n in set(int(n) for n in re.findall(r'(?:#|/issues/|issue\s+)(\d{1,4})\b',ptext,re.I)):pi[n].add(x['number'])
 info[x['number']]=ptext[:6500]
for x in ol:
 for n in set(int(n) for n in re.findall(r'(?:/pull/|PR\s*#?)(\d{1,4})\b',str(x.get('comments')),re.I)):
  if n in info:pi[x['number']].add(n)
with open(d/'candidates.tsv','w') as f,open(d/'all.tsv','w') as ff:
 for x in out:
  slug=x['f'].split('/')[1];linked=set(n for n,t in info.items() if slug in t)
  for n in x['issues']:linked|=pi[n]
  print(x['f'],x['issues'],sorted(linked),x['covered'],x['first'][:150],sep='\t',file=ff)
  if x['hits'] and not x['covered']:print(x['f'],x['issues'],sorted(linked),x['hits'][0],sep='\t',file=f)
print('prs/issues',len(pls),len(ol),'hits',sum(bool(x['hits']) and not x['covered'] for x in out),flush=True)
print(run('git','log','--oneline',pm+'..'+m)[:410])
