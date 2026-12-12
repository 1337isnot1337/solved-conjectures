from q import *
import subprocess,collections,concurrent.futures as cf
g=lambda *args: subprocess.check_output(['git',*args],text=True,stderr=subprocess.DEVNULL)
ps={x['n']:x for x in map(json.loads,(d/'pulls.jsonl').read_text().splitlines())}
files={}; comm={}; cd={}
for n,x in a.items():
 f=d/f'c{n}.json'
 if not f.exists():continue
 cd[n]=z=json.loads(f.read_text())
 comm[n]=[q['body'] for q in z['comments']['nodes']]
print('open, read, missing, comments',len(a),len(cd),set(a)-cd.keys(),sum(map(len,comm.values())))
print('merge',collections.Counter((ps[n]['base'],x.get('mergeStateStatus'),str(x['commits']['nodes'][0]['commit']['statusCheckRollup'] and x['commits']['nodes'][0]['commit']['statusCheckRollup']['state'])) for n,x in cd.items() if n in ps))
for label in ('main','research'):
 files[label]=g('ls-tree','--name-only','-r','origin/'+label).splitlines()
 (d/(label+'-ls')).write_text('\n'.join(files[label]))
 def res(ls):return {x.split('/')[1] for x in ls if re.match('^results/[^/]+/README.md$',x)}
 print(label,len(res(files[label])))
only=res(files['research'])-res(files['main'])
print('only research results',len(only),sorted(only)[:32])
fresh=set(map(int,(Path(os.environ["start"])/"fresh").read_text().split()))
def check(n):

 p=ps[n]; x=a[n]; c=cd[n]; b='origin/'+p['base']
 if p['base'].startswith('review/'):
  b=next((cd[i]['headRefOid'] for i,z in ps.items() if z['head']==p['base']), c.get('baseRefOid','origin/main'))
 sha=c['headRefOid']
 if n not in fresh and p['sha']==sha:
  old=json.loads((d/f"p{n}.json").read_text())
  if old.get('sha',sha)==sha and old.get('base',p['base'])==p['base']:
   paths=old['files'];texts=old['review']
   dirs=sorted({z.split('/')[1] for z in paths if z.startswith('results/')})
   return f"{n} {p['base']} {c['mergeStateStatus']} {c['commits']['nodes'][0]['commit']['statusCheckRollup']} {len(paths)} {len(texts)} {','.join(dirs[:3])} {p['t'][:78]}"
 try: paths=g('diff' ,'--name-only',b+'...'+sha,'--','results','docs','research','scripts','README.md').splitlines()
 except: return f"{n} MISSING {sha}"
 dirs=sorted({z.split('/')[1] for z in paths if z.startswith('results/')})
 prooffiles=[x for x in paths if re.search(r'(proof|result|review|audit|resolution|theorem|source|check|counterexample|prior|cover|note|summary|README).*\.md$',x,re.I) and x!='README.md']
 texts=[]
 for f in prooffiles[:10]:
  try: raw=g('show',sha+':'+f)
  except:continue
  texts.append((f,raw[:650], [s[:420] for s in raw.splitlines() if re.search('^#+ .*(cope|onclusion|tatement)|remains open|independent.*review|partial result|solves? the|answer(s|ed)? .*question|withdraw|not a solution',s,re.I)][:10]))
 (d/f'p{n}.json').write_text(json.dumps({'files':paths,'review':texts,'sha':sha,'base':p['base']},ensure_ascii=False))
 return f"{n} {p['base']} {c['mergeStateStatus']} {c['commits']['nodes'][0]['commit']['statusCheckRollup']} {len(paths)} {len(texts)} {','.join(dirs[:3])} {p['t'][:78]}"
with cf.ThreadPoolExecutor(max_workers=2) as e:
 out=list(e.map(check,ps));(d/'summary').write_text('\n'.join(out)+'\n')
 print('missing prs',len([x for x in out if 'MISSING' in x]))
pub=['#'+str(n) for n in ps if 1695 in a and n!=1695 and re.search(r'#'+str(n)+r'\b',(a[1695]['b'] or '')+' '.join(comm[1695]))]
if (d/'p1695.json').exists():
 try:
  hist=g('show',cd[1695]['headRefOid']+':docs/history-2026-12-11-12.md')
  (d/'pr1695').write_text(hist);pub+=['#'+str(n) for n in ps if n!=1695 and re.search(r'(?:#|/pull/)'+str(n)+r'\b',hist)]
 except:pass
print('mentioned by 1695',len(set(pub)))
with open(d/'issues-toc','w') as f:
 for n,x in a.items():
  if not x['pr']:
   bodies=[x['b'] or '']+comm.get(n,[])
   recent=' '.join(bodies[-3:])
   hits=[z[:200] for b in bodies for z in b.splitlines() if re.search(r'published on|merged (in|to)|prior resolution|resolution confirmed|complete (resolution|proof)|withdraw|publication PR|solved in|full proof|on main|on .main.|full solution|ready for publication',z,re.I)]
   if hits:print(n,x['t'][:66],hits[-1],file=f)
