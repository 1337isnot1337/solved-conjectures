from szego import *
from scipy.optimize import minimize_scalar
from scipy.integrate import simpson
import sys,time
def density(m,tstep=.2,cut=20):
 start=time.time()
 t=np.arange(0,cut+tstep/2,tstep)
 f=noise(m,np.array([m]),t)[0]
 mean=np.angle(noise(m,np.array([m]),[.01])[0,0])/.01
 def rho(x):return simpson(np.real(f* np.exp(-1j*t*(x+mean))),x=t)/pi
 grid=np.linspace(-3,2,501)
 vals=[rho(u) for u in grid]
 mins=[(round(grid[j],3),round(vals[j],7)) for j in range(1,len(grid)-1) if vals[j]<min(vals[j-1],vals[j+1])]
 print(m, 'mean',round(mean,6), 'min',mins[:6], 'max',round(max(vals),6),'phi',np.around(f[[int(a/tstep) for a in [4,8,12,16,20]]],6), 'sec',round(time.time()-start,2),flush=True)
 np.savez('noise%d'%m,t=t,f=f,mean=mean,grid=grid,vals=vals)
for mm in map(int,sys.argv[1:]):density(mm)
