from pathlib import Path
import os
s=(Path(os.environ['f'])/'forest_bounds.hpp').read_text()
s=s.replace('if (dp % 2)','''cerr<<"level "<<dp<<" H "<<root.lo*1e-12<<" "<<root.hi*1e-12<<" after "<<(root.lo-v.hi)*1e-12<<" "<<(root.hi-v.lo)*1e-12<<" tot "<<ans.lo*1e-12<<" "<<ans.hi*1e-12<<endl;
      if(dp==1) for(int u=0;u<=33;u+=3){
      int l=n-u;auto v=reg[l].v,rr=reg[l].raw,g=reg[l].b;
      cerr<<"remove "<<u<<" v "<<v.lo<<" "<<v.hi<<" R "<<rr.lo<<" "<<rr.hi<<" B "<<g.lo<<" "<<g.hi<<" P "<<disjointSum(l,0,0).p.lo*1e-12<<" "<<disjointSum(l,0,0).p.hi*1e-12<<endl;}
      if (dp % 2)''')
Path('local.hpp').write_text(s)
t=Path('local.cpp').read_text().replace('#define WILD_NUMBER_SOCKET_PAIR_LIBRARY\n#include "hub_pair_bounds.cpp"','#include "local.hpp"')
t=t[:t.index(' for(int q=3;')]+'}\n'
Path('diag.cpp').write_text(t)

