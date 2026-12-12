from pathlib import Path
s=Path('lower.cpp').read_text().replace('h=22','h=23').replace('popcount(S)>=k-1','popcount(S)>=k')
s=s[:s.index('   if(good)')]+'''   if(!good){cerr<<"anti witness\\n";exit(2);}
   put(good);
'''+s[s.index('   return;\n }\n int best='):]
Path("cover.cpp").write_text(s)
