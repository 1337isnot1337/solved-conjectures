from pathlib import Path
s=Path('ssplit.py').read_text().replace('obj=cp.Minimize(x[N]*100)','ineq.append(x[N]==0); obj=cp.Minimize(x[3]*100)').replace("np.save('spl","np.save('var")
Path('vsplit.py').write_text(s)
