from pathlib import Path
import os,json,sys,collections,subprocess as sp,re
d=Path(os.environ['ST'])/sys.argv[1]
def read(n):return json.loads((d/(n+'.json')).read_text())
g=read('gql');o=read('open');runs=collections.Counter()
for p in g.values():runs[p['baseRefName'],p['mergeStateStatus'],str((p['commits']['nodes'][0]['commit'].get('statusCheckRollup') or {}).get('state'))]+=1
print(runs)
if (d/'closed.json').exists():
 closed=read('closed');print('closed',' '.join(str(x['number'])+'='+str(x.get('state_reason')) for x in closed if x.get('closed_at','')>='2026-12-12T10:18:22Z')[:540])
if (d/'issues.json').exists():
 I=read('issues');P=read('pullRequests');print('tracked',len(I),len(P),sum(i['comments']['totalCount'] for i in I+P),sum(x.get('reviews',{}).get('totalCount',0) for x in P))
 for x in I:
  if x['number'] in (231,314,350,1397,1400,1703,1263,1142,1414,950):print(x['number'],x['title'][:50])
 seen=collections.defaultdict(set)
 for x in I+P:
  for c in x['comments']['nodes']:
   if c['createdAt']<'2026-12-12T10:18:22Z':continue
   if re.search(r'\b(prior resolution|prior external|external resolution|already resolved|superseded|withdrawn|previously solved|prior proof|prior disproof)\b',c['body'],re.I):seen['prior'].add(x['number'])
   if re.search(r'(?:[Cc]omplete (?:solution|proof|resolution|disproof|answer)|resolves? (?:the |this )?(?:original |full |general )?(?:conjecture|problem|question)|[Ff]ull (?:resolution|answer|theorem)|[Cc]ounterexample to)',c['body']):seen['claim'].add(x['number'])
 print({k:sorted(v)[:60] for k,v in seen.items()})
 if (d/'main.policy').exists():
  main=(d/'main.policy').read_text().splitlines();research=(d/'research.policy').read_text().splitlines();print('missing policy lines',len(set(main)-set(research)))
for file in ['catalogue-provenance','build-manifest']:
 if (d/(file+'.json')).exists():
  a=read(file);print(file, str({k:str(v)[:62] for k,v in a.items() if k.lower() in ['mode','source','commit','commit_sha','source_commit','count','catalogue','results_count','ref','built_at','main_sha','sha','source_sha','total']})[:260],list(a)[:10])
if (d/'host.json').exists():print('host',[(x['id'],x['name'][:20],x['status'],x['conclusion'],x['created_at']) for x in read('host')[:3]])
print('unmatched',[(x['number'],x['title'][:41]) for x in o if x['number']>1820 and x['number'] not in {int(n) for n in g}])
