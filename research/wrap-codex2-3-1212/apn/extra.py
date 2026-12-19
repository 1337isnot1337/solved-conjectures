import requests,os,concurrent.futures,urllib.parse,sys,json
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=38);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={'aix.pdf':'https://aixiv.online/pdf/2612.03215','lee':'https://api.github.com/repos/leeejunmarshall/ai-math-results/releases?per_page=30','author':'https://darrion.net/','data':'https://raw.githubusercontent.com/Darrionat/dim8-quadratic-apn-exclude-multiplicities/main/README.md','wiki2':'https://en.wikipedia.org/api/rest_v1/page/html/List_of_unsolved_problems_in_mathematics','mathdis':'https://mathdiscoveries.org/','orig2':'https://arxiv.org/pdf/2510.12008','fig':'https://api.figshare.com/v2/articles/35224090','zen':'https://zenodo.org/api/records/24776338','zen2':'https://zenodo.org/api/records/24776529','arxiv2':'https://export.arxiv.org/api/query?search_query=all:%22APN%20functions%22&max_results=55&sortBy=submittedDate&sortOrder=descending'}
for a in ['W4416710105','W7204260943']:
 D['c'+a]='https://api.openalex.org/works?filter=cites:'+a+'&select=id,title,abstract_inverted_index&per_page=100'
D['s2t']='https://api.semanticscholar.org/graph/v1/paper/arXiv:2608.23888/citations?fields=title,externalIds,publicationDate,abstract&limit=100'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
