import numpy as np,json
from fractions import Fraction as F
from math import prod
x=np.fromfile('../high/net/grid.bin','<u8')
h=np.fromfile('../high/net/heights.bin','<u2')
i=x%13!=0
x=x[i];h=h[i]
x.tofile('grid.bin');h.tofile('heights.bin')
print(len(x))
