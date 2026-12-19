import re,os,json,subprocess as sp,collections
from pathlib import Path
w=Path(os.environ['W'])
read=lambda k:json.loads((w/(k+'.json')).read_text());c=read('comments');prs=read('prs');a={i['number']:i for i in read('open')};prsby={i['number']:i for i in prs}
def git(*cmd):return sp.check_output(['git',*cmd],text=True,errors='replace')
def tree(b,*d):return {f:sh for ln in git('ls-tree','-r',b,'--',*d).splitlines()for x,f in [ln.split('\t',1)]for sh in [x.split()[-1]]}
def batch(b):
 p=sp.Popen(['git','cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
 for k,sha in b.items():
  p.stdin.write((sha+'\n').encode());p.stdin.flush();u=p.stdout.readline().split();yield k,p.stdout.read(int(u[-1])+1).decode('utf8','replace')
 p.stdin.close();p.wait()
mt=tree('origin/main','results','docs/research-results','CONTENTS.md','README.md')
rt=tree('origin/research','research','results','docs/research-results')
print('refs',[git('rev-parse','--short',p).strip()for p in ['origin/main','origin/research']])
print('mt rt',len(mt),len(rt))
con=collections.defaultdict(list);mds={};pathsByPR={};resultdirs=set()
for p in prs:
 n=p['number'];b=p['head']['sha'];base='origin/'+p['base']['ref']
 if p['base']['ref'] not in ['main','research']:
  base=p['base']['sha']
  if sp.run(['git','cat-file','-e',base+'^{commit}'],stderr=sp.DEVNULL).returncode:
   sp.run(['git','fetch','--no-tags','-q','origin',base],check=True)
 diff=git('diff','--raw','--no-abbrev','--no-renames',base+'...'+b,'--','results','docs/research-results','research','docs/erdos-sauer-research.md').splitlines()
 pathsByPR[n]=[ln.split('\t')[-1] for ln in diff]
 for line in diff:
   fl,item=line.split('\t',1);sh=fl.split()[3]
   if sh=='0'*40: continue
   if item.startswith('results/'):resultdirs.add(item.split('/')[1])
   if item.endswith('.md') and item not in ('README.md','CONTENTS.md'):mds[(n,item)]=sh
 for number in re.findall('(?:#|/issues/)(\\d+)',(p['body']or '')+' '+p['title']+' '+ ' '.join(t['body'] for t in c.get(str(n),[]))):
  if int(number) in a and int(number) not in prsby:con[int(number)].append(n)
print('PR docs',len(mds),'packages',len(resultdirs))
txt={k:body[:8500] for k,body in batch({**{(0,f):s for f,s in rt.items() if f.endswith('.md') and mt.get(f)!=s},**{(-1,f):s for f,s in mt.items() if f.endswith('.md')},**mds})}
print('doc counts',collections.Counter('research' if x==0 else 'main' if x==-1 else 'PR' for x,f in txt))
matches=collections.defaultdict(set);rheads=[];done=[];raw=[]
for (n,f),b in txt.items():
 for number in re.findall('(?:/issues/|#)(\\d+)',b):
  k=int(number)
  if k in a and k not in prsby: matches[k].add((n,f))
 if n!=0:continue
 if re.search(r'(?:full (?:proof|result|resolution|solution)|complete (?:proof|disproof|resolution|answer|solution)|conjecture (?:is|has been) (?:false|proved|resolved)|status.{0,10}(?:proved|solved)|we (?:settle|resolve|disprove))',b[:4600],re.I):
  raw.append(f)
  if f.split('/')[1] not in resultdirs and ('results/'+f.split('/')[1]+'/README.md') not in mt: rheads.append(f)
def desc(n):return (a[n].get('body') or '')+'\n'+'\n'.join(t['body']for t in c.get(str(n),[]))
with (w/'triage.tsv').open('w')as out:
 for k,i in a.items():
  if k in prsby:continue
  s=desc(k);m=matches[k];ps=sorted(set(p for p,f in m if p>0).union(con[k]).union(set(int(n)for n in re.findall('(?:/pull/|#)(\\d+)',s)if int(n) in prsby)))
  hit=[f for n,f in m if n==-1 and f.endswith('README.md')];ress=[f for n,f in m if n==0 and f in rheads]
  if not ps and re.search('(?:full (?:proof|result|resolution|solution)|complete (?:proof|disproof|resolution|answer|solution)|conjecture (?:is|has been) (?:false|proved|resolved)|published on .?main)',s[-1800:],re.I):done.append(k)
  print(k,i['title'],','.join(map(str,ps)),','.join(hit),','.join(ress),s.strip().replace('\n',' ')[-360:],sep='\t',file=out)
print('unlinked signal',done);print('research signals',len(raw),len(rheads));print('main partial / PR corresp',[(i,len(pathsByPR[i]))for i in (1529,1695,1703,1693,1686,1704) if i in pathsByPR])
(w/'candidates').write_text('\n'.join(rheads)+'\n')
(w/'prpaths.json').write_text(json.dumps(pathsByPR))
