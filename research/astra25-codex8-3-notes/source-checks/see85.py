import json,pathlib,bs4
p=pathlib.Path('src85')
for f in ['recent','today','full','author','hex','hexalt','palt','walters','dc0','dc1','gh','ghr','formal']:
 try:
  a=(p/f).read_text()
  if f in ('recent','today'):print(f,[(x['issue_url'].split('/')[-1],x['created_at'],x['body'][:116]) for x in json.loads(a) if x['issue_url'].endswith('/835') or '#835 ' in x['body']][-2:])
  elif f in ('full','author'):print(f,' '.join(bs4.BeautifulSoup(a,'html.parser').stripped_strings)[:630])
  elif f.startswith('dc'):print(f,[x['attributes']['titles'][0]['title'] for x in json.loads(a)['data']][:10])
  elif f=='walters':print(f,[x['links']['self'] for x in json.loads(a)['files']][:6])
  else:print(f,a[:280])
 except Exception as e:print(f,str(e)[:45])
