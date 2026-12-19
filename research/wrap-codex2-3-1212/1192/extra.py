exec(open('screen.py').read().split('D={')[0])
D={'ulam':'https://www.ulam.ai/research/erdos1192.pdf','cites':'https://api.openalex.org/works?filter=cites:W2075124669&per_page=100','vela':'https://problems.science/problems/erdos-problems/1192','cio':'https://conjectures.io/problems/erdos1192-erdos-1192','gcl':'https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/1192/','wiki2':'https://en.wikipedia.org/api/rest_v1/page/html/List_of_unsolved_problems_in_mathematics','epi':'https://erdosproblems.ai/problems/1192','ref':'https://www.renyi.hu/~p_erdos/1980-03.pdf'}
for i,t in enumerate(['"additive bases" AND "representation"','"Erdős" AND "mean square"','creators.name:Henriksson AND "basis"','creators.name:Vela AND "1192"','"additive basis" AND "construction"','"1192" AND "additive"','"1192" AND "Pilatte"','"just basis" AND "Ruzsa"','"representation function" AND "basis"']):
 D['ex'+str(i)]='https://api.datacite.org/dois?query='+urllib.parse.quote(t)+'&page%5Bsize%5D=100&sort=-created'
for z in ['24896112','24988780']:
 try:
  for e in json.load(open('z'+z))['files']:
   if e['key'].lower().endswith('.pdf'):D[z+'.pdf']=e['links']['self']
 except:pass
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
