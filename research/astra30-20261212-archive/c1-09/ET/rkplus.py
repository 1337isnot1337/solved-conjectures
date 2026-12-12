import numpy as np
W=np.load('all12.npy')+np.load('W18.npy')
np.save('plus',W)
