"""At each node check the exclusive mass still available to the selected labels."""
import sys
from pathlib import Path as P

if not __debug__:
    raise RuntimeError("Enable assertions")
base=out=P.cwd()
D=P(sys.argv[1])
sub=[z.split() for z in (D/'patterns13.tsv').read_text().splitlines()[1:]]
data={z[0]:z[2:15]for s in (D/'lifted.tsv').read_text().splitlines()[1:]if (z:=s.split())}
assert len(sub)==94 and len(data)==2946
assert all(len(data[z[0]])==13 and 0<int(z[3])<=10**12 for z in sub)
assert all(0<=int(v)<=10**12 for z in sub for v in data[z[0]])
var='''const map<int,array<I,13>> charges={
'''+''.join('{'+str(int(r[0])*64+int(r[2]))+',{'+','.join(data[r[0]])+'}},\n' for r in sub)+'''};
array<I,13> chargesNow;
I singleCost, prior[40];
const map<int,I> singleCosts={
'''+''.join('{'+str(int(r[0])*64+int(r[2]))+','+r[3]+'},\n'for r in sub)+'''};'''
s=(base/'refined.cpp').read_text().replace('void init(int id){',var+'''
void init(int id){
 chargesNow=charges.at(id*64+subset);singleCost=singleCosts.at(id*64+subset)*Q;
 for(auto& d:chargesNow)d*=Q;
''').replace(' I price[F]={};',''' I price[F]={};
 vector<I> rates;
 for(int t=0;t<i;t++)if(5040%branch[t])rates.push_back(prior[t]);''').replace('  for(auto &g:extraFees){','  vector<I> estimates;for(auto &g:extraFees){').replace('    for(int u=0;u<F;u++)reserve[u][k]', '''    I amount=g.v*max(x,y);
    if(amount<=singleCost)continue;
    estimates.push_back(amount);
    for(int u=0;u<F;u++)reserve[u][k]''').replace('   auto *r=reserve[u];','''   if(!u){
    if(k<due)return true;
    sort(estimates.begin(),estimates.end(),greater<I>());
    rates.insert(rates.end(),estimates.begin(),estimates.begin()+due);
   }
   auto *r=reserve[u];''').replace('  for(int u=0;u<F;u++){\n    int a=z[0]*wa[u]', '''  if(5040%g.m){assert(g.v==T);rates.push_back(T*max(z[0],z[1]));}
  for(int u=0;u<F;u++){
    int a=z[0]*wa[u]''').replace(' BackAll back; Save save(4);',''' assert(rates.size()==13);
 sort(rates.begin(),rates.end(),greater<I>());
 I partial=0;
 for(int j=12;j>=0;j--){
  partial+=rates[j];if(partial<=chargesNow[j])return true;
 }
 BackAll back; Save save(4);''').replace('  chosen[i]=r;edges++;','''  if(5040%m&&(-neg)*T<=chargesNow[12])continue;
  prior[i]=(-neg)*T;chosen[i]=r;edges++;''')
(out/'refined.cpp').write_text(s)
(out/'project.h').write_text((base/'project.h').read_text().replace('   if(opt&&I(peak)', '''   if(opt&&g.v*(*max_element(g.a.begin(),g.a.end()))<=singleCost)return;
   if(opt&&I(peak)''').replace('    I c=g.v*(peak', '''    if(opt&&g.v*g.a[j]<=singleCost)continue;
    if(!opt&&5040%actual&&g.v*g.a[j]<=chargesNow[12])continue;
    I c=g.v*(peak'''))
