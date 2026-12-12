import sys,json
p={a['number']:a for a in json.load(open('open.json'))};c=json.load(open('all-comments.json'))
for raw in sys.argv[1:]:
 i=int(raw)
 if i not in p: continue
 b=p[i]; comments=c.get(raw,[])
 print(i,b['title'],b['body'][:235] if b['body'] else '')
 if comments:print(comments[-1]['created_at'],comments[-1]['body'][:300], '...',comments[-1]['body'][-180:])
