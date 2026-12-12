from html.parser import HTMLParser
import sys,re
class T(HTMLParser):
 def __init__(self):super().__init__();self.skip=False;self.a=[]
 def handle_starttag(self,tag,attrs):
  if tag in ('script','style'):self.skip=True
  if tag=='a':self.a.append(' '+str(dict(attrs).get('href',''))+' ')
 def handle_endtag(self,tag):
  if tag in ('script','style'):self.skip=False
 def handle_data(self,data):
  if not self.skip:self.a.append(data)
for x in sys.argv[1:]:
 p=T();p.feed(open(x).read());open(x+'.txt','w').write(re.sub(r'[ \t]+',' ',re.sub(r'\n\s*\n','\n',''.join(p.a))))
