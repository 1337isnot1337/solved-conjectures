from pathlib import Path
s=Path("indep.py").read_text().replace("from palette","from base")
s=s.replace("if s0%3==s1%3 or (s0//3)&(s1//3):","if (s0//2)&(s1//2):")
s=s.replace("M=~(np.eye(n,dtype=bool))","M=np.ones((n,n),dtype=bool)")
s=s.replace("for r in (0,1,2)","for r in (1,2)")
s=s.replace("if np.any(M[np.ix_(I,I)]):continue","if np.any(M[np.ix_(I,I)]):continue")
s=s.replace("if np.any(M[np.ix_(I,U)].sum(axis=0)==0):continue","if np.any(M[np.ix_(I,U)].sum(axis=0)==0):continue")
Path("signedind.py").write_text(s)
