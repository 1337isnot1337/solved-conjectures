from pathlib import Path
import json,sys,subprocess as s,re,collections,datetime
p=Path(sys.argv[1])
def git(*args):return s.check_output(['git','-C','tree',*args]).decode()
r=git('rev-parse','origin/research').strip()
m=git('rev-parse','origin/main').strip()
start=sys.argv[2] if len(sys.argv)>2 else '072c7b440'
z={int(f.stem):json.loads(f.read_text()) for f in (p/'issues').glob('*.json')}
checks={int(y):v for y,v in json.loads((p/'checks.json').read_text()).items()}
def clean(t,n=100):return (' '.join(re.sub(r'https?://[^ )\\]]+',lambda a:'ref-'+a.group().split('/')[-1][:8],str(t)).split()))[:n]
def scope(t):
 re_yn=r'(?i)\b(?:complete(?:d)?[ -](?:proof|solution|theorem|answer|disproof|resolution)|proves? (?:the (?:full |original )?)?(?:conjecture|question)|(?:full|unconditional) (?:result|proof|solution|resolution)|settles?\\b|(?:refut|disprov|solv|answer)s?(?:ed|es)? (?:the |both |all )?(?:original |full )?(?:problem|question|conjecture)|prior resolution|counterexample|(?:publication|promotion) (?:PR|candidate)|ready for publication)'.replace('\\\\','\\')
 re_n=r'(?i)\b(?:partial|unfinished|pending|open (?:gap|case|claim|question)|remains open|intermediate|not a (?:full|complete|solution)|no (?:full|complete|solution|resolution)|not (?:settle|resolve|prove|ready|yet)|unproved|formali[sz]ation|formal verification|blocker)\b'
 major=list(re.finditer(re_yn,t))
 weak=list(re.finditer(re_n,t))
 return ('Y' if major else '-')+('P' if weak else '-'),clean(t[max(0,major[-1].start()-24):major[-1].end()+62],104) if major else ''
def dirs(sha,prefix='results'):
 return {k.split('\t')[1]:k.split()[2] for k in git('ls-tree',sha+':'+prefix).splitlines() if k.split()[1]=='tree'}
md=dirs(m);rd=dirs(r)
print(m,r,'catalogue dirs',len(md),len(rd),'only research',sorted(rd.keys()-md.keys()))
(p/'refs').write_text(m+'\n'+r+'\n')
pd=collections.defaultdict(set)
prlist=collections.defaultdict(list)
tracked=collections.defaultdict(set)
for n,pr in checks.items():
 t=z[n]
 for f in t['files']:
  v=f['filename'].split('/')
  if len(v)>=2 and v[0] in ('results','research'):pd[v[1]].add(n)
 links=set(int(w) for w in re.findall(r'(?:#|/issues/)(\d+)',(t['title'] or '')+'\n'+(t['body'] or '')))
 for l in links:
  if l in z and l not in checks:tracked[l].add(n)
 a=pr['commits']['nodes'][0]['commit']['statusCheckRollup'] or {}
 ctx=a.get('contexts',{}).get('nodes',[])
 state=a.get('state','NO CHECK')
 fail=[v.get('name') or v.get('context') for v in ctx if (v.get('conclusion') or v.get('state')) in ('FAILURE','CANCELLED','TIMED_OUT','STARTUP_FAILURE')]
 prlist[(pr['baseRefName'],pr['mergeStateStatus'],state,pr['reviewDecision'])].append(n)
with (p/'groups').open('w') as out:
 for k,ls in sorted(prlist.items(),key=str):
  print(k,len(ls),*ls,file=out)
with (p/'prs').open('w') as out:
 for n,j in sorted(checks.items()):
  t=z[n]
  print(n,j['baseRefName'][0],j['headRefOid'][:9],j['mergeStateStatus'][:4],(j['commits']['nodes'][0]['commit']['statusCheckRollup'] or {}).get('state','--')[:4],j['reviewDecision'] or '',clean(t['title'],72),','.join(k for k in pd if n in pd[k])[:105],file=out)
with (p/'candidates').open('w') as out,(p/'barriers').open('w') as barrier,(p/'closure').open('w') as closure:
 for n,t in sorted(z.items()):
  if n in checks:continue
  ts=t['updated_at']
  d=[t]+t['discussion']; docs=' '.join(str(c.get('body') or '') for c in d)
  a,b=scope(docs)
  ps=set(tracked.get(n,set()))|{int(k) for k in re.findall(r'(?:#|/pull/)(\d+)',docs) if int(k) in checks}
  fs={k for k in re.findall(r'(?:/|[ (`])results/([a-z0-9-]+)',docs) if k in md}
  ps |= set().union(*(pd[f] for f in re.findall(r'(?:/|[ (`])(?:results|research)/([a-z0-9-]+)',docs)))
  s1=f"{n} {a} {ts[5:16]} {','.join(map(str,sorted(ps))) or '-'} {clean(t['title'],59)}"
  if ts>'2026-12-11T19:50:00Z' or a[0]=='Y':
   print(s1,b or clean(d[-1].get('body'),68),file=out)
   if not ps:print(s1,b or clean(d[-1].get('body'),68),file=barrier)
  if fs or re.search(r'(?i)(?:published (?:on|to) .?main|merged (?:as|to|on|into) .?main|prior resolution (?:confirmed|found)|closed as|previously proved|withdraw(?:al|n))',docs):
   print(s1,','.join(sorted(fs))[:62],clean(d[-1].get('body'),76),file=closure)
changes=collections.defaultdict(list)
for path in git('diff','--name-only','--diff-filter=AM',start,r,'--','research/').splitlines():
 name=path.split('/')[1]
 changes[name].append(path)
data=git('log','--pretty=format:^%h %s','--name-only',start+'..'+r,'--','research/').splitlines()
loc=collections.defaultdict(set)
for x in data:
 if x.startswith('^'): line=x
 if x.startswith('research/'):loc[x.split('/')[1]].update(int(w) for w in re.findall(r'#(\d+)\b',line))
proc=s.Popen(['git','-C','tree','cat-file','--batch'],stdout=s.PIPE,stdin=s.PIPE)
def read(name):
 proc.stdin.write((r+':'+name+'\n').encode());proc.stdin.flush()
 head=proc.stdout.readline()
 n=int(head.split()[-1]);data=proc.stdout.read(n);proc.stdout.readline()
 return data.decode(errors='replace')
with (p/'artifact').open('w') as g,(p/'summaries').open('w') as h,(p/'unlinked').open('w') as j:
 for name,paths in sorted(changes.items()):
  full=[];statuses=[]
  for path in sorted(paths,key=lambda t:(Path(t).name.lower()!='readme.md',len(t))):
   if not path.endswith(('.md','.tex','.rst','.txt')):continue
   text=read(path);full.append(text)
   marks=[x for x in text.splitlines() if re.search(r'(?i)(?:^#|^\\*\\*)?\\s*(?:[\\#*\\d. ]*\\b(?:theorem|status|result|scope|proof|claim|audit|partial|review|verification|main|prior|open|conclusion|counterexample)|.*\\b(?:self-review|remains open|not (?:prove|settle|resolve)|complete solution|fully proved))'.replace('\\\\','\\'),x[:178])]
   if marks:statuses.append(' '.join([Path(path).name,*marks[:4]])[:490])
   print(name,Path(path).name,clean(text,178),clean(' '.join(marks[:6]),266),file=h)
  a,b=scope(' '.join(full))
  members=set(loc[name]);prs=set(pd[name])
  for l in members:prs.update(tracked.get(l,()))
  data=f"{name} {len(paths)} {a} {','.join(map(str,sorted(members))) or '-'} {','.join(map(str,sorted(prs))) or '-'} {clean(' '.join(full),89)}"
  print(data,file=g)
  if not prs:print(data,b,file=j)
proc.stdin.close();proc.wait()
print('PRs',len(checks),'changed research',len(changes),'files',sum(map(len,changes.values())))
