from surcharge import *
a,b1,b3=tables()
json.dump(dict(b1=ceil(b1*L),far=tail(b3)),open("costs.json","w"))
from kernel import external
json.dump(external(),open('bins.json','w'))
from conclude import g,limits
high=up(sum(w[13:])*ceil(b1*L),V)
fourth=up(g*ceil(b1*L)*sum(w[3:]),V*V)
allcosts=(high,fourth,limits(12,180,32),tail(b3))
assert allcosts==(49946405749,57558579906,180442531413,83849772386)
assert sum(allcosts)==371797289454
print('exclusions',*allcosts,sum(allcosts))
