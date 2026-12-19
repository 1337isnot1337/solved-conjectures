import bs4,json,sys,re,pathlib
for tag in sys.argv[1:]:
 p=pathlib.Path('src'+tag)
 def read(key):return json.loads((p/key).read_text())
 print(tag)
 for file in sorted(p.iterdir()):
  key=file.name
  try:
   if key.startswith('dc'):print(key, [x['attributes']['titles'][0]['title'][:77] for x in read(key)['data'] if re.search('ramsey|eulerian|narayana',x['attributes']['titles'][0]['title'],re.I)][:7])
   elif key=='sem':
    papers=[x['citingPaper'] for x in read(key)['data']];print('citing',len(papers),[x['title'][:51] for x in papers if re.search('size.linear|linear|subdiv|triangle|eulerian|positive|positivity',x['title'],re.I)][:12])
   elif key in ('hex0','hex1'):print(key,[x['title'][:67] for x in read(key)['works']][:6])
   elif key=='recent':print(key,len(read(key)),read(key)[-1]['body'][:260])
   elif key.startswith('extra') and file.read_bytes()[:4]!=b'%PDF':
    t=' '.join(bs4.BeautifulSoup(file.read_text(),'html.parser').stripped_strings)
    print(key,t[:165] if key not in ['extra1','extra7'] else t[-520:])
  except Exception as e:print(key,str(e)[:25])
