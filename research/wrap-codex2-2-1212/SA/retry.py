from pathlib import Path
s=Path('screen.py').read_text()
s=s[:s.index('def run')]+'''
z={k:url for k,url in z.items() if not Path(k).exists()}
for i,work in enumerate(['W3107619927','W4296905093','W4318016882']):
 z['csequel'+str(i)]='https://api.openalex.org/works?per_page=200&filter=cites:'+work
 z['seq'+str(i)]='https://api.openalex.org/works/'+work
z['ssen1']='https://api.semanticscholar.org/graph/v1/paper/arXiv:2011.13678/citations?fields=title,abstract,url,year&limit=500'
z['sopc']='https://api.opencitations.net/index/v2/citations/doi:10.1002/jcd.21585'
z['repos']='https://api.github.com/search/repositories?q=Steiner+Ramsey+sail'
z['wid']='https://api.datacite.org/dois?prefix=10.83295&query=Steiner%20sail'
'''+s[s.index('def run'):]
exec(s.replace("timeout=50","timeout=100"))
