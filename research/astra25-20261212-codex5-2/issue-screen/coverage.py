from pathlib import Path
import re,os,json,subprocess as sp,sys,collections
d=Path(__file__).parent
git=lambda *a,inp=None:sp.check_output(['git',*a],input=inp)
load=lambda f:json.load(open(d/(f+'.json')))
m=sys.argv[1] if len(sys.argv)>1 else (d/'refs').read_text().splitlines()[1]
r=sys.argv[2] if len(sys.argv)>2 else (d/'refs').read_text().splitlines()[2]
old='c568ea65d'; prev='4ec9154dd'
o={x['number']:x for x in load('open') if 'pull_request' not in x}
pr={x['number']:x for x in load('prs')}
cl={x['number']:x for x in load('closed')}
cc=load('comments')
def df(k,h):
 return git('diff','--name-only','--diff-filter=AM',k,h,'--','research','results').decode().splitlines()
def batch(h,names):
 res=git('cat-file','--batch',inp=''.join(h+':'+x+'\n' for x in names).encode())
 off=0
 for name in names:
  k=res.index(b'\n',off); n=int(res[off:k].split()[-1]); yield name,res[k+1:k+n+1].decode(errors='replace');off=k+2+n
def scan(k,h,published):
 files=df(k,h)
 groups=sorted({p.split('/')[1] for p in files if p.endswith('.md')})
 allfiles=git('ls-tree','-r','--name-only',h,'--','results','research').decode().splitlines()
 names=[p for p in allfiles if p.endswith('.md') and p.split('/')[1] in groups and (p in files or re.search(r'/[^/]*(?:README|PROOF|AUDIT|REVIEW|SOURCES|STATUS|RESOLUTION).*\.md$',p,re.I))]
 stats=collections.defaultdict(lambda:dict(issues=set(),topics=[],conclusions=[],review=[],files=[]))
 for p,s in batch(h,names):
  g=p.split('/')[1]; info=stats[g];info['files'].append(p)
  info['issues'].update(int(n) for n in re.findall(r'(?:(?:github\.com/1337isnot1337/solved-conjectures/)?issues/|(?:[Ii]ssue|[Tt]racking)\s*#?)(\d+)\b',s))
  if p.endswith('/README.md'):info['topics'].append(s[:220])
  for a in re.split('\n\\s*\n',s):
   text=re.sub(r'\s+',' ',a)
   if re.search(r'\b(?:complete (?:resolution|solution|proof|answer|disproof)|we (?:answer|disprove|settle|resolve|prove)|counterexample|remains (?:open|unresolved)|unconditional|claim is false|this proves|earlier (?:solution|resolution|proof)|prior resolution|withdraw|theorem[\s.:*]|partial (?:result|theorem|answer))\b',a,re.I):info['conclusions'].append([p,text[:620]])
   if re.search(r'\breview|checked|audit|priority|prior art|verified',a,re.I):info['review'].append([p,text[:540]])
 for info in stats.values():info['issues']=sorted(info['issues'])
 (d/('mcover.json' if published else 'rcover.json')).write_text(json.dumps(stats,ensure_ascii=False))
 return stats
main=git('show',m+':README.md').decode()
ranked=set(re.findall(r'\*\*\d+\.\*\*\s+\[[^\n]+?\]\(results/([^/]+)/\)',main))
published=set(re.findall(r'\(results/([^/]+)/\)',main))
before=set(re.findall(r'\(results/([^/]+)/\)',git('show',old+':README.md').decode()))
with open(d/'coverout','w') as f:
 print(m,r,'ranks',len(ranked),'dirs',len(published),'new',len(published-before),'removed',before-published,file=f)
 for floor,h,ism in [(old,m,True),(prev,r,False)]:
  stats=scan(floor,h,ism)
  print('main' if ism else 'research',len(stats),'md',sum(len(i['files']) for i in stats.values()),file=f)
  with open(d/('mcases' if ism else 'rcases'),'w') as g:
   for name,a in sorted(stats.items()):
    active=set(a['issues'])&o.keys()
    linked=[n for n,v in pr.items() if name in (v['body'] or '')+v['head']['ref'] or re.search(r'(?:#|/issues/)('+'|'.join(str(i) for i in active if i>=30)+r')\b',v['body'] or '') and any(i>=30 for i in active)]
    print('R' if name in ranked else ('P' if name in published else '-'),name,','.join(str(n) for n in a['issues'])[:85],'OPEN',','.join(str(n) for n in active),'PR',','.join(map(str,linked))[:98], 'n',len(a['conclusions']),len(a['review']),file=g)
    if ism and name in ranked and active:print('ranked open',name,sorted(active),file=f)
    if not ism and name not in published and not linked and a['conclusions']: print('novel screen',name,sorted(active),file=f)
print((d/'coverout').read_text()[:1450])
