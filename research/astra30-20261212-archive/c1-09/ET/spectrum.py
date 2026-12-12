from sdp5 import *
A=sp.load_npz('five_A.npz');M=sp.load_npz('flags.npz')
for F in A,M,A@A.T,M.T@M:
 print(F.shape,F.nnz,'max nnz',max(F.getnnz(0)),max(F.getnnz(1)),np.percentile((np.array(F.power(2).sum(axis=0))[0])**.5,[0,2,50,98,100]))
print('zero rows in diagonal',(A@A.T).diagonal().min())
Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
p=np.load('feas_inequality.npy')
print(np.percentile(p,[0,20,50,60,70,90,100]))
