import json,glob,re
x=json.load(open("ver"));print(x["metadata"]["title"]);print(re.sub(r'<[^>]+>',' ',x['metadata'].get('description',''))[:640]);print([z['links']['self']for z in x['files']][:3])
for f in glob.glob("dc?"):
 a=json.load(open(f)); title=[(i['id'],t['title'][:118]) for i in a['data'] for t in i['attributes']['titles'] if re.search(r'Balan.{0,3}Jiang|factorization.{0,50}(positive|entrywise|matrix|operator)|positive.{0,40}(summable|factorization)',t['title'],re.I)]
 print(f,a['meta']['total'],title[:8])
for f in glob.glob('pc?'):print(f,[i['citingPaper']['title'] for i in json.load(open(f))['data']][:7])
for f in glob.glob('pal?')+glob.glob('aix?'):
 s=open(f).read();print(f,[s[max(m.start()-31,0):m.end()+41] for m in re.finditer('Balan.{0,5}Jiang|2405.06154|2409.20372|Bandeira',s,re.I)][:3])
for f in ['a0','a1','a2','a3']:print(f,json.load(open(f)).get('title'))
