import json,subprocess as sp
queries=['"Gyárfás-Sumner"','"Gyarfas-Sumner"','"2611.06699"','"induced trees"','"Erdős 738"','"2302.08922"']
qs=['repo:1337isnot1337/solved-conjectures '+x for x in queries]
qs+=['repo:'+repo+' ("Gyárfás-Sumner" OR "Gyarfas-Sumner" OR "2611.06699" OR "Erdos 738")' for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','PrincipiaMathOrg/math-solutions']]
q='query {'+''.join('q%d:search(type:ISSUE,query:%s,first:40){issueCount nodes{ ...on Issue{url title} ...on PullRequest{url title} }}'%(j,json.dumps(x,ensure_ascii=False)) for j,x in enumerate(qs))+'}'
z=sp.check_output(['gh','api','graphql','-f','query='+q]);open('sources','wb').write(z)
for i,x in enumerate(json.loads(z)['data'].values()):
 if x:print(i,x['issueCount'],[j['url'].split('/')[-1] for j in x['nodes']])
