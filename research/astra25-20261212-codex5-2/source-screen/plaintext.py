from html.parser import HTMLParser
import sys
class T(HTMLParser):
 mute=False
 def handle_starttag(self,t,a):
  if t in ['script','style','noscript','svg']:self.mute=True
 def handle_endtag(self,t):
  if t in ['script','style','noscript','svg']:self.mute=False
 def handle_data(self,x):
  if not self.mute and x.strip():print(' '.join(x.split()))
for name in sys.argv[1:]:
 with open(name+'.txt','w') as f:
  old=sys.stdout;sys.stdout=f
  T().feed(open(name).read())
  sys.stdout=old
