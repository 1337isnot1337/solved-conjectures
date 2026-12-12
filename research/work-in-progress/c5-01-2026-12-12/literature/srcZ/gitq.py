import json,subprocess,pathlib
t=' "disjoint congruence classes" OR "disjoint residue classes" OR "large gcd" '
groups=['repo:1337isnot1337/solved-conjectures','repo:the-omega-institute/trureturing','repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','repo:PrincipiaMathOrg/math-solutions repo:leanprover-community/mathlib4','repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards']
qs=[('ISSUE',x+t) for x in groups[:-1]]+[('REPOSITORY',t+'in:name,description,readme'), ('ISSUE','"disjoint residue classes" "Sun"'),('REPOSITORY','"disjoint residue classes" "Sun" in:readme'),('ISSUE','repo:1337isnot1337/solved-conjectures "disjoint congruence classes"'),('ISSUE','repo:the-omega-institute/trureturing "disjoint congruence classes"'),('ISSUE','repo:lefttosolve2/open-math-agents "disjoint congruence classes"')]
qs+= [('ISSUE', 'repo:1337isnot1337/solved-conjectures "disjoint residue classes"'), ('ISSUE', '"0604347" "Sun"'), ('REPOSITORY','"disjoint residue classes" "gcd" "Sun" in:readme'), ('ISSUE','"Sun" "gcd"')]
q='query {'+'\n'.join('q%d:search(type:%s,query:%s,first:30){issueCount repositoryCount nodes{ ...on Issue{url title} ...on PullRequest{url title} ...on Repository{nameWithOwner} }}'%(i,typ,json.dumps(s)) for i,(typ,s) in enumerate(qs))+'}'
z=subprocess.run(['gh','api','graphql','-f','query='+q],capture_output=True);pathlib.Path('gitq').write_bytes(z.stdout);print(z.stderr.decode()[:260])
for key,v in (json.loads(z.stdout).get('data') or {}).items():
 if v: print(key,v['issueCount']+v['repositoryCount'],[(x.get('nameWithOwner') or (x['url'].split('/')[-1]+':'+x['title']))[:95] for x in v['nodes']][:14])
