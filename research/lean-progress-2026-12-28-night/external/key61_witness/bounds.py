"""Short independent arithmetic checks used in the compatibility proof."""
from fractions import Fraction as F
from math import prod, ceil
S=(2,3,5,7,11,17,19,23,29)
Q=(31,37,41,43,47,53,59,61,67,71,73)
assert prod(1-F(1,p) for p in S)/2 > F(8555,100000)
assert F(1,257)+prod(1+F(1,p) for p in Q)-1 < F(251,1000)
assert 1/(2*F(22619520)) > max(F(n,10**15)for n in (10761173,4092037,8865240,21324245))
assert all(l<257<=h for l,h in ((127,1021),(173,1531),(197,2048),(223,3072),(233,4096),(251,8192)))
assert 9248432398>9140320253
assert [ceil(18252*(1-F(z,10**9))) for z in (0,180207336,496893134,935460069)]==[18252,14963,9183,1178]
