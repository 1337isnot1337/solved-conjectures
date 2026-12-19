from tlit import *
def ep(num,issue,terms,queries,repos,dois=[],extras={}):
 urls={'page':'https://www.erdosproblems.com/'+num,'forum':'https://www.erdosproblems.com/forum/thread/'+num,'claims':'https://www.erdosproblems.com/forum/thread/'+num+'/proof-claims','report':'https://www.erdosproblemaday.com/report/'+num,'fc':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/'+num+'.lean','ulam.pdf':'https://www.ulam.ai/research/erdos'+num+'.pdf','ai':'https://aixiv.online/problems/erdos-'+num,'gcl':'https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/'+num.zfill(4)+'/','recent':'gh repos/1337isnot1337/solved-conjectures/issues/'+issue+'/comments?per_page=100',**extras}
 get(num,terms,urls,queries,repos,[],dois)
 sp.run([sys.executable,str(d/'plaintext.py')]+[f for f in ['page','forum','claims','report','ai','gcl'] if (d/num/f).exists()],cwd=d/num)
 sp.run([sys.executable,str(d/'showlit.py'),num],stdout=open(d/num/'summary','w'))
if __name__=='__main__':
 if sys.argv[1]=='617':
  ep('617','45',['"Erdős problem 617"','"Erdős" "617" "coloring"','"balanced colorings" "Gyárfás"','"Erdős" "Gyárfás" "affine planes"'],['"Erdos617"','"balanced coloring" "Gyarfas"','"Erdos problem 617"'],['"Erdos 617" in:readme','"balanced coloring" Gyarfas in:readme'],['DOI:10.1016/S0012-365X(98)00323-9'],{'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22balanced+colorings%22+OR+all:%22balanced+colourings%22&sortBy=submittedDate&sortOrder=descending&max_results=25','authorsG':'https://users.renyi.hu/~gyarfas/'})
 if sys.argv[1]=='734':
  ep('734','780',['"Erdős" "734" "Purdy"','"Erdős problem 734"','"block size" "Purdy" "Erdős"','"lines" "Purdy" "linear space"'],['"Erdos734"','"Erdos" "Purdy" "block size"','"Erdos problem 734"'],['"Erdos 734" in:readme','"Erdos" Purdy "block size" in:readme'],[],{'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22Erdos-Purdy%22+OR+all:%22block-sizes%22&sortBy=submittedDate&sortOrder=descending&max_results=25'})
