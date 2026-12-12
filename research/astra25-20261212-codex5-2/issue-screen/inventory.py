import json,re,os,collections,pathlib,subprocess
d=pathlib.Path(__file__).parent
load=lambda f:json.load(open(d/(f+'.json')))
op=load('open');cl=load('closed');pr=load('prs');ps=load('prstate');com=load('comments')
print(len(op),len(cl),len(pr),len(ps));print(collections.Counter((x['baseRefName'],x['mergeStateStatus'],x['reviewDecision'],x['isDraft']) for x in ps))
print(collections.Counter((x['baseRefName'],(x['commits']['nodes'][0]['commit']['statusCheckRollup'] or {}).get('state')) for x in ps))
for x in op+cl:
 n=x['number'];tt=x['title']+' '+(x['body'] or ''); comments=com.get(str(n),[]);latest=comments[-1]['body'] if comments else ''
 if re.search(r'\bsail\b|\bGranath\b|2011\.13678|jcd\.21585|C15\s+configuration|Steiner triples?',tt+' '+latest,re.I):print(n,x['state'],x['title'][:110])
with open(d/'recent','w') as out,open(d/'handoff','w') as ho:
 for x in op:
  if 'pull_request' in x: continue
  n=x['number'];comments=com.get(str(n),[]);latest=comments[-1]['body'] if comments else x['body'] or ''
  snippet=re.sub(r'\s+',' ',re.sub(r'\]\(https?.*?\)',']',latest))
  line=f"{n} {x['updated_at'][:16]} {x['title'][:75]} | {snippet[:360]}"
  if re.search('solved|clos(es|ed|ing)|full proof|full (result|resolution)|complet(e|ed) (written|disproof|proof|resolution)|publish|merged|promot|prior resolution|withdraw|hand.?off|counterexample|settles',snippet,re.I):print(line,file=ho)
  print(line,file=out)
with open(d/'prtable','w') as out:
 for x in ps:
  print(x['number'],x['baseRefName'],x['mergeStateStatus'],x['reviewDecision'],(x['commits']['nodes'][0]['commit']['statusCheckRollup'] or {}).get('state'),x['headRefOid'][:10],x['title'],file=out)
print('Merged',[(x['number'],x['title'][:48]) for x in cl if x['closed_at']>='2026-12-12T14:31' and x.get('pull_request',{}).get('merged_at')])
