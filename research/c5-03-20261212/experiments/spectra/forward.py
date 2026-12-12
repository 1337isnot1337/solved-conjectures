exec(open("screen.py").read().split('u={')[0])
exec(open("screen.py").read().split('def go',1)[0][:0])
u={}
for i,doi in enumerate(['10.4171/JEMS/587','10.48550/arXiv.1109.1407','10.48550/arXiv.1103.4508']):
 u['od'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
 u['sd'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
u.update({'kom':'https://arxiv.org/pdf/1512.04234','univ':'https://arxiv.org/pdf/1703.02172','fengref':'https://www.math.cuhk.edu.hk/~djfeng/fengpapers/Pisot/Feng.pdf','fengwork':'https://www.math.cuhk.edu.hk/~djfeng/publications.html','ard':'https://export.arxiv.org/api/query?search_query=all:%22Pisot%22+AND+all:%22gaps%22&max_results=70','omega':'https://trureturing.org','mori':'https://api.github.com/repos/morluto/jacobian/issues/2892/comments'})
exec('def go'+open("screen.py").read().split('def go',1)[1])
for f in pathlib.Path().glob('od[012]'):
 try:go(('c'+f.name,'https://api.openalex.org/works?filter=cites:'+json.loads(f.read_text())['id'].split("/")[-1]+"&per_page=200"))
 except Exception as e:print(str(e)[:100])
