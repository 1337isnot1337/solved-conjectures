import os,subprocess,json,collections,re,sys
from pathlib import Path
W=Path(os.environ['WORK'])
R=Path(os.environ["REC"])
d=json.load(open(R/'inventory.json')); predecessor=json.load(open(W/'recon-1046'/'inventory.json'))
iss=[x for x in d.values() if 'headRefOid' not in x];prs=[x for x in d.values() if 'headRefOid' in x]
main,rs=(R/'tips').read_text().splitlines()
def git(*a):return subprocess.check_output(['git',*a]).decode(errors='replace')
def content(i):return ' '.join([i['title']]+[x['body'] for x in i['comments']['nodes']])
blob={i['number']:content(i) for i in d.values()}
old={v['databaseId'] for i in predecessor.values() for v in i['comments']['nodes']}
new={i['number']:[v['body'] for v in i['comments']['nodes'] if v['databaseId'] not in old] for i in iss+prs}
def anchors(b):return {int(i) for i in re.findall(r'(?:#|/(?:pull|issues)/)([0-9]{1,5})\b',b)}
def lines(b):return ' '.join(b.split())[:148]
prnos={p['number'] for p in prs}
print('PR state',collections.Counter((p['baseRefName'],p['mergeStateStatus']) for p in prs),'closed',len(predecessor.keys()-d.keys()),sorted(predecessor.keys()-d.keys()),'comments',sum(map(len,new.values())))
mainres=(R/'mainResults').read_text().splitlines()
researchres=(R/'researchResults').read_text().splitlines()
mainblobs={}
for i in mainres:
 p=f'results/{i}/README.md'
 try:b=git('show',f'{main}:{p}')
 except:continue
 mainblobs[i]=anchors(b)
def nodes(b):return sorted(anchors(b).intersection({i['number'] for i in iss}))
hits=[]; groups=collections.defaultdict(list)
for p in (R/'changed').read_text().splitlines():
 b=git('show',f'{rs}:{p}')
 name=p.split('/')[1]
 ids=nodes(b)
 groups[name].append((p,b,ids))
linked=[]
for name,vals in sorted(groups.items()):
 b=' '.join(z[1] for z in vals)
 ids=sorted(set(sum([z[2] for z in vals],[]))|{i['number'] for i in iss if '/'+name+'/' in blob[i['number']]})
 ids=[i for i in ids if i not in {156,1695}]
 linkedpr=sorted({p['number'] for p in prs if '/'+name+'/' in blob[p['number']]}|set().union(*[anchors(blob[i])&prnos for i in ids]))
 pr=','.join(map(str,linkedpr[:7])) or '-'
 l=' '.join(z[0].split('/')[-1] for z in vals)
 if (re.search('(PROOF|AUDIT|REVIEW|CHECKS)',l,re.I) or re.search('(?:complete (?:resolution|proof)|resolves (?:the|both)|full (?:proof|resolution))',b,re.I)):
  summary=next((lines(r) for z in vals for r in z[1].splitlines() if re.search(r'(?:resol|partial|candidate|status|unconditional|claim|conjecture|open problem)',r,re.I)),lines(b))
  hits.append(f"{name} {'+'.join(map(str,ids[:5]))} >{pr} {summary}")
 linked.append((name,ids,linkedpr,l))
(R/'proofmap').write_text('\n'.join(hits)+'\n')
json.dump(linked,open(R/'links.json','w'))
print('changed folders',len(groups),'main research overlap',len(set(mainres)&set(researchres)),'proof audit or result hits',len(hits))
patt=r'(?:complete (?:resolution|proof|theorem|argument|solution)|fully (?:resolve|solve)|prior (?:resolution|solution)|main (?:now )?(?:includes|contains)|resolves? (?:the (?:full|original)|both)|full (?:resolution|proof|solution|theorem)|closed as|published on main)'
with open(R/'leads','w') as f:
 for j in iss:
  n=j['number'];x=[z for z in new[n] if re.search(patt,z,re.I)]
  if not x:continue
  prs1=sorted(anchors(blob[n])&prnos)
  print(n,prs1[:4],j['title'][:47],lines(x[-1]),file=f)
with open(R/'live','w') as f:
 for i in iss:
  n=i['number']; matches=[s for s in mainres if (n in mainblobs.get(s,[]) or ('/main/results/'+s+'/') in blob[n])]
  if matches:print(n,i['title'][:46],'+'.join(matches[:3]),lines(blob[n][-165:]),file=f)
with open(R/'stale','w') as f:
 for i in iss:
  c=i['comments']['nodes']
  if c and c[-1]['createdAt']<'2026-12-11T14:45:' and re.search(r'claim|reserv|working on',c[-1]['body'],re.I) and not re.search('releas|pause|withdraw|hand.?off|open for',c[-1]['body'],re.I):print(i['number'],str(c[-1]['createdAt'])[:16],i['title'][:50],lines(c[-1]['body']),file=f)
for k in ['proofmap','live','leads','stale']:
 print(k,len((R/k).read_text().splitlines()))
