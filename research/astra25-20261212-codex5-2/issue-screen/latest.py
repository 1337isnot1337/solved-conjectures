import json,grab
q=' '.join('i%d:issue(number:%s){number stateReason title comments(last:2){nodes{body url}}}'%(n,n) for n in [870,233,187,1363,1379,1767,156,1345,997,1268,1862,1648,786,348])
s=grab.query(q)
open('latest.json','w').write(json.dumps(s))
for x in filter(None,s.values()):
 print(x['number'],x['stateReason'],x['comments']['nodes'][-1]['body'][:360] if x['comments']['nodes'] else x['title'])
