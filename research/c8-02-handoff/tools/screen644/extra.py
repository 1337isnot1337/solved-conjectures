import os
os.chdir('..')
exec(open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace("screen1508","screen644"))
url.clear()
doi='10.1016/S0012-365X(99)00114-4'
url.update({'ss1':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oc1':'https://api.opencitations.net/index/v2/citations/doi:'+doi,'oa1':'https://api.openalex.org/works/https://doi.org/'+doi,'publ':'https://kostochk.web.illinois.edu/publ.html','xcc':'https://raw.githubusercontent.com/xccElephant/erdos-644-transversal-bounds/main/README.md','xccheads':'gh:repos/xccElephant/erdos-644-transversal-bounds/commits?per_page=5','omega':'gh:repos/the-omega-institute/trureturing/issues/9792','ocom':'gh:repos/the-omega-institute/trureturing/issues/9792/comments?per_page=100', 'fcl':'gh:repos/google-deepmind/formal-conjectures/issues/849/comments?per_page=100','gp':'gh:repos/grandchallenge/MATH-PROGRAMME/issues/1915','reg':'gh:repos/TheJustinSunPrize/awards/pulls/2860/files','foo':'gh:repos/google-deepmind/formal-conjectures/pulls/7359/files'})
for i in json.load(open("ghq1.res"))["items"]:
 if 'lefttosolve' in i['html_url']:url['opr'+str(i['number'])]='gh:repos/lefttosolve2/open-math-agents/pulls/'+str(i['number'])+'/files?per_page=100'
with F.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(save,url))
