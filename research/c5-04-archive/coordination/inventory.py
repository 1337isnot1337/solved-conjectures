import json,subprocess as sp,re,collections as co,pathlib,os,sys
from pathlib import Path
def load(p):return [json.loads(x) for x in open(p+'.jsonl')]
def git(*args):return sp.check_output(['git','-C','src',*args],text=True,errors='replace')
def tree(b):
 return {p:h for row in git('ls-tree','-r',b).splitlines() for h,p in [row.split(maxsplit=3)[2:]]}
def folders(t,base='results'):
 return {p.split('/')[1] for p in t if p.startswith(base+'/') and p.endswith('/README.md')}
I={r['number']:r for r in load('open')};P={r['number']:r for r in load('prs')};C={r['number']:r for r in load('closed')}
comments={int(i):cs for i,cs in json.load(open('comments.json')).items()};print('comments',sum(len(comments.get(i,[])) for i in I),sum(x['comments'] for x in I.values()))
def bodies(i):return [I[i]['body'] or '']+[r['body'] for r in comments.get(i,[])]
M=tree('origin/main');R=tree('origin/research');branch=P[1695]['sha'];B=tree(branch)
print('result readme counts',*[len(folders(t)) for t in (M,R,B)])
print('R results not main',sorted(folders(R)-folders(M))[:22])
print('Batch minus main',len(folders(B)-folders(M)))
print('files in 1695',len([p for p,h in B.items() if M.get(p)!=h]))
docM=git('show','origin/main:README.md')
print('new landed files from other branches', sorted(k for k in folders(M)-folders(R) if k not in docM)[:15])
prdocs={};linked=co.defaultdict(set);refs=co.defaultdict(set)
for i in I:
 for b in bodies(i):
  for s in re.findall(r'(?:#|/pull/|/issues/)([0-9]+)\b',b):
   j=int(s);refs[i].add(j)
   if i in P and j in I and j not in P:linked[j].add(i)
   if j in P and i not in P:linked[i].add(j)
published=set();proofs=[];prfiles={};wanted={}
for i,pr in P.items():
 sha=pr['sha']; files=git('diff','--name-only','--diff-filter=AM','origin/'+pr['base']+'...'+sha).splitlines()
 prfiles[i]=files
 for p in files:
  if p.endswith('.md') and (re.search('/(README|[^/]*(?:AUDIT|PROOF|REVIEW|[Ss]ource)[^/]*)\\.md$',p) or p.startswith(('results/','research/'))):
   wanted.setdefault(f'{sha}:{p}',[]).append(i)
for p,h in R.items():
 if p.startswith(('research/','results/')) and p.endswith('.md') and h!=M.get(p):
  wanted.setdefault(h,[]).append(p)
def readobjs():
 p=sp.Popen(['git','-C','src','cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
 for key,vals in wanted.items():
  p.stdin.write((key+'\n').encode());p.stdin.flush();l=p.stdout.readline().strip().split()
  if len(l)<3:continue
  h=l[0].decode();n=int(l[-1]);s=p.stdout.read(n+1).decode(errors='replace')
  yield h,vals,key,s
 p.stdin.close();p.wait()
records={};submitted=set();checks=co.Counter()
for h,vals,key,s in readobjs():
 for i in vals:
  if type(i)==int:
   submitted.add(h);prdocs.setdefault(i,[]).append((key.split(':',1)[1],s[:100]))
   if re.search('prior.{0,5}(art|resol)|source check|earlier proof|novelty',s,re.I):checks['source',i]+=1
   if re.search('proof|theorem|counterexample|proposition',s,re.I):checks['proof',i]+=1
  else:
   records[i]=(h,s)
with open('prsum','w') as f:
 for i,pr in P.items():
  if i in refs[1695]:published.add(i)
  print(i,pr['base'],int(pr['draft']),('bundle' if i in published else 'own'),len(prfiles[i]),checks['proof',i],checks['source',i],pr['title'][:76],file=f)
print('Open PRs in bundle references',len(published),'proof files',len(submitted),'R records',len(records))
mainblobs=set(M.values());batchblobs=set(B.values())
with open('rcheck','w') as f:
 for file,(h,s) in sorted(records.items()):
  if h in submitted|mainblobs|batchblobs:continue
  if (file.endswith('/README.md') or re.search('review|audit',file,re.I)) and re.search(r'(independent(ly)? (mathematical )?(review|audit|check).{0,50}(pass|confirm|complete|no gap|accept)|review (pass|succeed)|accept for publication|ready (for|to) (promot|publish|publication)|complete (written )?(resolution|solution|proof) of (the )?(original|full|conjecture))',s,re.I):
   ids={int(k) for k in re.findall(r'(?:#|/issues/)(\d+)\b',s)}
   print(file,list(ids.intersection(I))[:8],list(ids.intersection(C))[:4],s.splitlines()[0][:85],file=f)
with open('candidates','w') as f:
 for i in I:
  if i in P or i in (1,156) or not comments.get(i):continue
  s=bodies(i)[-1]
  if not linked[i] and re.search('publication|[Ss]olved|[Aa]ccepted|[Rr]eviewed|[Pp]rior resolution|[Cc]omplete (written )?(proof|solution|resolution)|on .?main',s) and not re.search('not (yet )?(a |an )?(complete|resol|solved)|remains open|unresolved|unreviewed|is open|no (complete|full|new|resolution|proof)|partial',s,re.I):
   print(i,I[i]['title'][:54],s[:125].replace('\n',' '),file=f)
print('coverage',len(linked),'topics with PRs')
json.dump(prfiles,open('prfiles.json','w'))
