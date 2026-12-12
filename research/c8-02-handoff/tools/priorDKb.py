exec(open("prior1508.py").read().split("with F.ThreadPoolExecutor")[0].replace('screen1508','screenDK'))
url.clear()
for j,i in enumerate(["W4406186648","W7160539302"]):
 url["cit"+str(j)]="https://api.openalex.org/works?filter=cites:"+i+"&per_page=100"
 url['sem'+str(j)]='https://api.semanticscholar.org/graph/v1/paper/ArXiv:'+['2501.03379','2605.05149'][j]+'/citations?fields=title,abstract,externalIds&limit=900'
for j,q in enumerate(['"common-activity" repo:the-omega-institute/trureturing','"occupancy stability"','"Davies" "Kang" "activity" repo:the-omega-institute/trureturing','"Caro-Wei" repo:the-omega-institute/trureturing','"occupancy" repo:1337isnot1337/solved-conjectures','"2602.02450" "occupancy"','"occupancy" "hard-core" repo:Okidoki9903/unsolved-science']):
 url['ghq1'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j in [24662,24687,12413]:
 for i,x in enumerate(['','/comments']):
  url['om'+str(j)+'_'+str(i)]='gh:repos/the-omega-institute/trureturing/issues/'+str(j)+x
for i,x in enumerate(['','/comments']):
 url['ok'+str(i)]='gh:repos/Okidoki9903/unsolved-science/issues/4482'+x
url['seo']='https://arxiv.org/pdf/2602.02450'
url['ree']='https://www.erdosproblems.com/search?search=occupancy'
url['wikiB']='https://en.wikipedia.org/w/api.php?action=parse&page=List_of_unsolved_problems_in_mathematics&format=json'
url['ox2']='https://trureturing.org/research/'
url['ross']='https://www.ru.nl/en/people/kang-r'
url['arxB']='https://export.arxiv.org/api/query?max_results=50&search_query='+u.quote('all:"occupancy fraction"')
with F.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(save,url))
