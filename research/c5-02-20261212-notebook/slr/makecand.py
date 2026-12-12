import pathlib
b=pathlib.Path("box.h").read_text()
b=b.replace("void make(){","vector<vector<Arc>> lefts,rights;\n void make(double boost=0.){").replace("e+r[i]>=s-r[j]-tol","e+r[i]+boost>=s-r[j]-tol").replace("cs.push_back({i,j,e-s});","cs.push_back({i,j,e-s+boost});").replace("span.emplace_back","lefts.push_back(move(L));rights.push_back(move(R));span.emplace_back")
s=pathlib.Path("hull.cpp").read_text()
t=pathlib.Path("sieve.cpp").read_text()
s=b+s[s.index("using VS"):s.index("int main(")]
t=t[t.index("struct State"):t.index(" void go(")].replace("Sieve:Solver","Sieve:Better").replace("State D;D.init(n+1,r);","State D;static_cast<Dom&>(D)=rel;")
s+=t+pathlib.Path("anchor.inc").read_text()
pathlib.Path("candidates.cpp").write_text(s)

