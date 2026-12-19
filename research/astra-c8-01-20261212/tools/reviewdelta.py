from extra import *
import subprocess
from pathlib import Path
s=Path(os.environ['start'])
g=lambda *args:subprocess.check_output(['git',*args],text=True,stderr=subprocess.DEVNULL)
prev={v["n"]:v for v in map(json.loads,(s/'prevopen').read_text().splitlines())}
prevRef=Path(os.environ["prev"]).read_text().splitlines()[-1]
main,research=(s/'refs').read_text().splitlines()
changes=g('diff','--name-only',prevRef+'..'+research,'--','research','results').splitlines()
updated={n for n in a if n not in prev or a[n]['u']!=prev[n]['u']}
prids=collections.defaultdict(set)
issueids=collections.defaultdict(set)
for n in a:
 body=' '.join([a[n]['b'] or '']+cc(n));links=set(map(int,re.findall(r'(?:#|/(?:pull|issues)/)(\d+)\b',body)))
 if n in ps:
  for i in links & (a.keys()-ps.keys()):prids[i].add(n);issueids[n].add(i)
 else:
  for p in links & ps.keys():prids[n].add(p);issueids[p].add(n)
print('changed issues/prs/files',len(updated-ps.keys()),len(updated&ps.keys()),len(changes))
old=s/'fresh0' if (s/'fresh0').exists() else s/'fresh'
fresh=set(map(int,old.read_text().split()))
for n in ps:
 if n not in fresh:continue
 try:z=art(n)
 except:continue
 text=' '.join(s for f,x,t in z['review'] for s in [x,*t])
 pattern=r'\b(partial|full resolution|prior resolution|remains open|not (?:yet )?solve|withdraw|completely resolves?|resolves?|complete (?:proof|result|answer|disproof|solution)|counterexample)\b'
 route=' '.join(dict.fromkeys(x.lower() for x in re.findall(pattern,text,re.I)))
 if z['review']:paths=[f for f,x,t in z['review'] if re.search('proof|review|audit',f,re.I)]
 else:paths=[]
 print('PR',n,','.join(map(str,sorted(issueids[n]-{156})[:4])),'|',str(state(n)),route[:43],len(paths),ps[n]['t'][:66])
print('Unlinked article leads')
for n in sorted(updated-ps.keys()):
 if prids[n]:continue
 texts=[a[n]['b'] or '']+cc(n)
 match=re.compile(r'\b(?:complet(?:e|ed|ely) (?:written )?(?:proof|resolution|disproof)|publication|counterexample|full (?:disproof|proof|resolution|result|solution)|refut(?:e|es|ed)|disprov(?:e|ed)|resolv(?:ed?|es)|on main|prior (?:art|resolution)|withdraw|solved|on research|verified)\b',re.I)
 hits=[w for w in texts[-4:] if match.search(w)]
 if hits:print(n,a[n]['t'][:56],hits[-1].replace('\n',' ')[:130])
print('Unlinked changed research packages')
delta=collections.defaultdict(list)
for f in changes:
 if f.endswith('.md') and '/' in f:delta['/'.join(f.split('/')[:2])].append(f)
with open(s/'articles','w') as out:
 for group,files in delta.items():
  log=g('log','--format=%s',prevRef+'..'+research,'--',group).splitlines()
  owners=set(map(int,re.findall(r'#(\d+)',' '.join(log))))
  tags=[];scopes=[];scanned=0
  for path in files:
   try:body=g('show',research+':'+path)
   except:continue
   scanned+=1
   owners.update(map(int,re.findall(r'(?:/issues/|#|/pull/)(\d{1,4})\b',body)))
   for l in body.splitlines():
    if re.search(r'\b(?:full (?:resolution|proof|answer|solution)|(?:complete|completed) (?:proof|resolution|solution|answer)|solves?|disproves?|settles?|counterexample|remains open|partial|prior resolution|unreviewed|reviewed|withdraw|correction|not a solution|resolves?|publication)\b',l,re.I):
     scopes.append(l[:230])
     tags.extend(re.findall(r'(?:full (?:resolution|proof|answer|solution)|(?:complete|completed) (?:proof|resolution|solution|answer)|solves?|disproves?|settles?|counterexample|remains open|partial|prior resolution|unreviewed|reviewed|withdraw|correction|not a solution|resolves?|publication)\b',l,re.I))
  owners&=a.keys();prs=(owners&ps.keys())|set().union(*(prids[n] for n in owners-{156} if n not in ps))
  tags=' '.join(sorted(set(w.lower() for w in tags)));print(group,scanned,sorted(owners)[:9],sorted(prs)[:10],tags,file=out)
  if not prs and tags and not re.fullmatch(r'(?:partial|remains open|unreviewed|not a solution| )+',tags):print('R',group,sorted(owners)[:6],tags[:97],(log or [''])[0][:65])
  for w in scopes[:12]:print('   ',w,file=out)
print('recent groups',len(delta))
print('open with work claim',[(n,a[n]['u'][:16]) for n in sorted(a) if any(re.search('claim|in progress|in-progress',lab,re.I) for lab in a[n]['l'])][:25])
