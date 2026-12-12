from prior import *
z={}
for label,url in [('oaPR','gh repos/lefttosolve2/open-math-agents/pulls/34826'),('oaFiles','gh repos/lefttosolve2/open-math-agents/pulls/34826/files'),('omegaRoot','gh repos/the-omega-institute/trureturing/git/trees/dev'),('form99','https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/Wikipedia/Conway99Graph.lean'),('mathreg','https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Combinatorics/SimpleGraph/StronglyRegular.lean'),('zenwu','https://zenodo.org/records/24834120'),('wu','https://raw.githubusercontent.com/zxcipo753/conway99-symmetry-free-exclusions/main/README.md'),('arxiv','https://export.arxiv.org/api/query?search_query=all:%2299-graph%22&sortBy=submittedDate&max_results=40'),('val2','https://api.datacite.org/dois?query=prefix:10.83295%20AND%20Conway&page%5Bsize%5D=50'),('twit','https://x.com/search?q=Conway%2099-graph'),('formalPR','gh repos/google-deepmind/formal-conjectures/pulls/6050')]:
 z[label]=url
for p0 in [b/('rep'+str(i)) for i in range(3)]:
 for d in json.load(open(p0))['items']:
  if d['size']<1:continue
  z['repo-'+d['full_name'].replace('/','-')]='https://raw.githubusercontent.com/'+d['full_name']+'/'+d['default_branch']+'/README.md'
for d in json.load(open(b/'alist'))['tree']:
 if d['path'].startswith("research/") and d['path'].endswith(".md"):
  z['archive-'+d['path'].split('/')[-1]]='https://raw.githubusercontent.com/1337isnot1337/conway-99/main/'+d['path']
for d in json.load(open(b/'oa'))['tree']:
 if 'Conway99Graph' in d['path']:
  z['oaFile-'+d['path'].split('/')[-1]]='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/'+d['path']
run(z)
for d in json.load(open(b/'omegaRoot'))['tree']:
 if d['path'].lower()=='problems':
  run({'omegaProblems':'gh repos/the-omega-institute/trureturing/git/trees/'+d['sha']+'?recursive=1'})
  v=json.load(open(b/'omegaProblems'))
  print("omega",v['truncated'],len(v['tree']))
  print([x['path']for x in v['tree'] if "Conway" in x['path']][:12])
