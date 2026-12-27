"""Change only the enumeration limit and the two dimensions that depend on it."""
from pathlib import Path as P
s=P('swift.cpp').read_text()
for a,b in [('lastM=1500','lastM=6480'),('m<=5040','m<=6480'),
            ('reserve[F][64]','reserve[F][80]'),('due+extraFees.size()<=64','due+extraFees.size()<=80')]:
 assert s.count(a)==1
 s=s.replace(a,b)
P('w13.cpp').write_text(s)

"""Generate the projection-aware forest for labels not dividing Q."""
from pathlib import Path as P
import sys
source=P('w13.cpp').read_text()
header=(P(sys.argv[1])/'engine'/'discount.h').read_text()
def sub(t,a,b):
 assert t.count(a)==1,a
 return t.replace(a,b)
for a,b in [
 ('vector<Group> extraFees;', 'vector<Group> extraFees;vector<int> realLabels;'),
 ('basis.clear();extraFees.clear();','basis.clear();extraFees.clear();realLabels.clear();'),
 ('int g=gcd(m,Q);extraFees.push_back', 'int g=gcd(m,Q);realLabels.push_back(m);extraFees.push_back'),
 ('#include "discount.h"','#include "project.h"')]:
 source=sub(source,a,b)
for a,b in [
 ('struct Vertex {int m;', 'struct Vertex {int m,actual;'),
 ('auto include=[&](const Group& g,bool opt){','auto include=[&](const Group& g,bool opt,int actual){'),
 ('if(g.v!=T)return;', '''if(!opt&&g.v!=T)return;
   assert(actual>=28&&actual<=6480&&gcd(actual,Q)==g.m);
   assert(g.v==(T*g.m+actual-1)/actual);'''),
 ('if(opt&&I(peak)*T<=price)return;','if(opt&&I(peak)*g.v<=price)return;'),
 ('Vertex x{m,{}};', 'Vertex x{m,actual,{}};'),
 ('I c=T*(peak-val(j));', 'I c=g.v*(peak-val(j));'),
 ('I(peak)*T-price<limit)x.v.push_back({-1,I(peak)*T-price});',
  'I(peak)*g.v-price<limit)x.v.push_back({-1,I(peak)*g.v-price});'),
 ('for(auto&g:gs)include(g,false);', 'for(auto&g:gs)include(g,false,g.m);'),
 ('if(due)for(auto&g:extraFees)include(g,true);', '''assert(realLabels.size()==extraFees.size());
 if(due)for(size_t k=0;k<extraFees.size();k++)include(extraFees[k],true,realLabels[k]);
 assert(graph.size()<=90);'''),
 ('return x.m<y.m;', 'return x.actual<y.actual;'),
 ('int d=gcd(x.m,y.m);', '''int d=gcd(x.m,y.m);
    if(gcd(x.actual,y.actual)!=d)continue;
    int G=lcm(x.m,y.m),M=lcm(x.actual,y.actual);
    assert(gcd(Q,M)==G&&M%G==0);
    I coefficient=T/(M/G);'''),
 ('c+=T*(a.r%2?wb[u]:wa[u])*hits;', '''assert(t.m==G);
         c+=coefficient*(a.r%2?wb[u]:wa[u])*hits;''')]:
 header=sub(header,a,b)
P('project.cpp').write_text(source)
P('project.h').write_text(header)

"""Specialize the projected overlap calculation to the remaining masks."""
from pathlib import Path as P
import sys,csv
p=P(sys.argv[1])
rows=list(csv.DictReader((p/'patterns13.tsv').open(),delimiter='\t'))
cases={(int(r['id']),int(r['mask'])):list(map(int,r['available_above192'].split(','))) for r in rows}
assert len(cases)==len(rows)==244
s=P('project.cpp').read_text()
def change(old,new):
 global s
 assert s.count(old)==1
 s=s.replace(old,new)
data=''.join('{%d,{%s}},\n'%(i*64+k,','.join(map(str,v))) for (i,k),v in sorted(cases.items()))
change('void init(){\n gs.clear();','const map<int,set<int>> pool={\n'+data+'};\nvoid init(int id){\n gs.clear();')
change('popcount(subset);init();','popcount(subset);init(id);')
change('else if(m<=lastM&&due){','else if(m<=lastM&&due&&pool.at(id*64+subset).count(m)){')
change('assert(pos==bits);','assert(pos==bits&&bits==6&&cutoff==13&&realLabels.size()==pool.at(id*64+subset).size()&&realLabels.size()>=due);')
change('fill_n(r+k,due,I((Z(Q)*T*25+lastM)/(lastM+1)));','fill_n(r+k,due,I(0));')
P('refined.cpp').write_text(s)
