import os
os.chdir('..')
exec(open('prior1508.py').read().split('with F.ThreadPoolExecutor')[0].replace('screen1508','screenStrong'))
url.clear()
for j,q in enumerate(['"Strong colorability"','"Strong choosability"','"Aharoni" "Haxell" "strong"','"strongly" "choosable" "Ziv"','"strong colouring" "Berger"','"strong coloring" "codegrees"','"strong colouring" "Haxell"','"Haxell" "chromatic number"']):
 url['dcn'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
url.update({'ssH':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1002/jgt.20300/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','opg':'https://www.openproblemgarden.org/op/strong_colorability', 'wp':'https://en.wikipedia.org/wiki/Strong_coloring', 'oaABZ':'https://api.openalex.org/works?filter=cites:W2008097118&per_page=100&select=title,publication_date,abstract_inverted_index,doi', 'oaLin':'https://api.openalex.org/works?filter=cites:W2769693038&per_page=100&select=title,publication_date,abstract_inverted_index,doi', 'haxell':'https://www.math.uwaterloo.ca/~pehaxell/', 'kAlon':'https://www.tau.ac.il/~nogaa/publications.html','ocH':'https://api.opencitations.net/index/v2/citations/doi:10.1002/jgt.20300'})
for j,q in enumerate(['strong colorability','strong choosability','strong coloring']):
 for a,b in [('hh','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pp','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
for ar in ['2607.01059','2611.21966','1907.00033','2406.17723','2506.09515','2001.05051','2103.09139','2611.26259','2612.00775']:
 url['paper'+ar]='https://arxiv.org/pdf/'+ar
with F.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(save,url))
