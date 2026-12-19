import json,os,sys,subprocess,collections,re,pathlib
d=pathlib.Path(os.environ['ST'])
def cmd(*a):return subprocess.check_output(a).decode().strip()
def tree(ref,dirs=['results','research','docs']):
 return {s.split('\t',1)[1]:s.split()[2] for s in cmd('git','ls-tree','-r',ref,'--',*dirs).splitlines() if s.endswith('.md')}
def load(f):return json.load(open(d/(f+'.json')))
def scan(ref,base):
 t=tree(ref)
 return t,{x:s for x,s in t.items() if x not in base or base[x]!=s}
main,rs=[cmd('git','rev-parse','origin/'+b) for b in ['main','research']]
print(main,rs,flush=True)
m=tree(main);r,rd=scan(rs,m);pub=tree('d51ee295b')
I,P=load('issues'),load('pullRequests')
print('Inventory',len(I),len(P),collections.Counter((p['baseRefName'],p['mergeStateStatus']) for p in P),flush=True)
print('comments',sum(len(x['comments']['nodes']) for x in I+P),'of',sum(x['comments']['totalCount'] for x in I+P),flush=True)
print('reviews',sum(len(x['reviews']['nodes']) for x in P),flush=True)
for t in [m,r,pub]:print(len(t),len(set(x.split('/')[1] for x in t if x.startswith('results/'))),flush=True)
print('research diff',len(rd),len(set(x.split('/')[1] for x in rd if x.startswith('research/'))),flush=True)
priorpath=pathlib.Path('prior/artifacts.jsonl')
prior=set(json.loads(row)[2] for row in open(priorpath))
print('match prior refs',sum(bool(s in prior) for s in rd.values()),flush=True)
pmap=collections.defaultdict(list)
for p in P:
 for num in re.findall(r'(?:#|/issues/)(\d{1,4})\b',p['body'] or ''):pmap[int(num)].append(p['number'])
im={}
for x in I:
 full=(x['body'] or '')+'\n'+'\n'.join(c['body'] for c in x['comments']['nodes'])
 im[x['number']]=(x['title'],full)
 for n in re.findall(r'/pull/(\d{1,4})\b',full):
  if int(n) in {p['number'] for p in P}:pmap[x['number']].append(int(n))
out=open(d/'im.tsv','w')
for n,(title,s) in im.items():print(n,','.join(str(x) for x in sorted(set(pmap[n]))),title,re.sub(r'\s+',' ',s[-240:]),sep='\t',file=out)
out.close()
ids=set(m.values())|set(pub.values())
ptexts={p['number']:str((p['body'],p['title'],p['comments']['nodes'],p['reviews']['nodes'])) for p in P}
pat=re.compile(r'(?:[Cc]omplete (?:solution|proof|resolution|disproof|answer)|resolves? (?:the |this )?(?:original |full |general )?(?:conjecture|problem|question)|[Ff]ull (?:resolution|answer|theorem|proof|solution)|[Dd]isprov(?:e|es|ed|al|ing) (?:the )?(?:full |original )?(?:conjecture|problem|question)|[Rr]eady for publication|[Rr]eview (?:passes|complete))',re.I)
cand=[];fresh=[];out=open(d/'rl.tsv','w');meta={}
allpaths=[(x,s) for x,s in rd.items() if x.startswith('research/') or s not in prior]
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cf:
 for i,(x,s) in enumerate(allpaths):
  cf.stdin.write((s+'\n').encode());cf.stdin.flush();head=cf.stdout.readline();size=int(head.split()[-1]);body=cf.stdout.read(size+1).decode(errors='replace')
  slug=x.split('/')[1];title=body.split('\n')[0][:132];ts=' '.join(body[:8000].split())
  ns=set(int(q) for q in re.findall(r'(?:#|/issues/|issue\s+)(\d{1,4})\b',body,re.I) if int(q) in im)
  pr=set(v for n in ns for v in pmap[n])
  if s not in prior: fresh.append(x)
  ma=pat.search(ts)
  key='review' if re.search('audit|review',x,re.I) else 'main' if x.endswith('README.md') else 'doc'
  if ma:
   pr.update(n for n,t in ptexts.items() if slug in t)
   if s not in ids and not pr:cand.append((x,sorted(ns),ts[max(0,ma.start()-22):ma.end()+70]))
  print(x,key,s in prior,s in ids,','.join(map(str,ns)),','.join(map(str,pr)),title,ts[:220],sep='\t',file=out)
print('fresh docs',len(fresh),'unmatched candidates',len(cand),flush=True)
json.dump(fresh,open(d/'fresh.json','w'));json.dump(cand,open(d/'cand.json','w'))
print(str(cand)[:1300])
