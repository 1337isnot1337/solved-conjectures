from tlit import *
g='gh repos/1337isnot1337/solved-conjectures/'
urls={k:v for k,v in json.load(open(d/'854/sources.json')).items() if k in ['page','forum','claims','report','ai','gcl','fc','recent','tree','ai854','authors','arxiv','oeis','seq2','github854']}
urls.update({'pr1432':g+'pulls/1432','q1695':g+'pulls/1695','qreceipt':g+'issues/comments/7643114161','venue':'https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/research/docs/prior-art-venues.md'})
get('854pre',['"Erdős problem 854"','"primorial" "gaps"','"Jacobsthal" "primorial" "differences"','"Ziller" "primorials"'],urls,['"Erdos854"','"primorial" "gaps"','"Erdos 854"'],['"Erdos 854" in:readme','"primorial" "Jacobsthal" in:readme'],[],['arXiv:2007.01808','arXiv:2311.06873'])
sp.run([sys.executable,str(d/'plaintext.py')]+[f for f in ['page','forum','claims','report','ai','gcl'] if (d/'854pre'/f).exists()],cwd=d/'854pre')
sp.run([sys.executable,str(d/'showlit.py'),'854pre'],cwd=d,stdout=open(d/'854pre'/'summary','w'))
