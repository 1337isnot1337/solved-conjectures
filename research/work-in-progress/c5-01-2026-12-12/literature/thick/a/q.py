import json,subprocess as sp
queries=[chr(34)+s+chr(34) for s in ["Hasse diagrams","metric shift","fat ladder","blow-up ladder","2407.16882","induced combs","shift subgraphs","Gyárfás-Sumner"]]
qs=['repo:1337isnot1337/solved-conjectures '+x for x in queries]
qs+=['repo:'+repo+' ("Gyárfás-Sumner" OR "Gyarfas-Sumner" OR "2407.16882" OR "Hasse diagrams")' for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','PrincipiaMathOrg/math-solutions']]
q='query {'+''.join('q%d:search(type:ISSUE,query:%s,first:40){issueCount nodes{ ...on Issue{url title} ...on PullRequest{url title} }}'%(j,json.dumps(x,ensure_ascii=False)) for j,x in enumerate(qs))+'}'
z=sp.check_output(['gh','api','graphql','-f','query='+q]);open('sources','wb').write(z)
for i,x in enumerate(json.loads(z)['data'].values()):
 if x:print(i,x['issueCount'],[j['url'].split('/')[-1] for j in x['nodes']])
