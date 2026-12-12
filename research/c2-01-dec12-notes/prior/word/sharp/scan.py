import re,json,glob,xml.etree.ElementTree as ET
titles={}
for p in glob.glob('dc[0-9]*'):
  j=json.load(open(p))
  print(p,j['meta']['total'],end=' ')
  for y in j['data']:
   a=y['attributes'];title=a['titles'][0]['title']
   if ('word-represent' in title.lower() or
       re.search('crown graph|representa(tion number|ble graph)|semi.?transitive|apex crown graph|multiplicit.+graph',title,re.I)):
      titles[title]=(y['id'],a['created'][:10])
print()
papers={}
for p in ['s0','s3']:
 for y in json.load(open(p))['data']:
  a=y["citingPaper"];papers[a["title"]]=(a['publicationDate'],a['abstract'])
root=ET.parse('ax')
for e in root.findall('{*}entry'):
 title=' '.join(e.find('{*}title').text.split())
 papers[title]=(e.find('{*}published').text[:10],e.find('{*}summary').text)
print(len(titles),len(papers))
for title,(ident,date) in sorted(titles.items(),key=lambda p:p[1][1],reverse=True):
 if date>="2026-07-01" or re.search('representa(tion number|bl.+graph.+conjecture)|crown graph|extremal.+represent',title,re.I):print(date,ident,title[:108])
for title,(date,a) in papers.items():
 if re.search(r'representation number|uniform word|upper bound on (the )?representation|representation of crown',title+' '+(a or ''),re.I):
  print(date,title[:115])
open('scanned','w').write(json.dumps([titles,papers]))
