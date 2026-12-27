#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdlib>
#include <cmath>
#include <fstream>
using namespace std;
using I=int64_t; using Z=__int128_t;
constexpr I S=1000000000000000LL;
I up(Z a,Z b){assert(a>=0&&b>0);return (a+b-1)/b;}
const int MAXQ=1<<20;
vector<int> primes;
void sieve(){vector<bool> is(MAXQ+1,true);is[0]=is[1]=false;for(int p=2;p<=MAXQ;p++)if(is[p]){primes.push_back(p);if(p<=MAXQ/p)for(int k=p*p;k<=MAXQ;k+=p)is[k]=false;}}
int inv(int a,int p){int b=1,k=p-2;while(k){if(k&1)b=I(b)*a%p;a=I(a)*a%p;k>>=1;}return b;}
struct Cell{int n,divs;I atom,hit;};
struct State{
 int Y;vector<Cell> v{{1,1,S/2,S/2}};vector<int> idx;vector<pair<int,int>> edges;I first=S/2;
 State(int y,const vector<pair<int,int>>& axes):Y(y),idx(y+1,-1){
  for(auto [p,c]:axes){
   first=up(Z(first)*(100LL*(p-1)+c),100LL*(p-1));
   int k=v.size();
   for(int i=0;i<k;i++){
    Cell a=v[i];v[i].atom=Z(a.atom)*(100LL*p-c)/(100LL*p);
    int base=a.divs;
    for(int e=1;a.n<=Y/p;e++){
     a.n*=p;a.divs=base*(e+1);
     a.hit=e==1?Z(a.hit)*c/(100LL*p):a.hit/p;
     a.atom=e==1?Z(a.atom)*c*(p-1)/(100LL*p*p):a.atom/p;
     v.push_back(a);
    }
   }
  }
  for(int i=0;i<(int)v.size();i++){assert(idx[v[i].n]==-1);idx[v[i].n]=i;}
  for(auto [p,c]:axes)for(int i=0;i<(int)v.size();i++)if(v[i].n%p==0){int j=idx[v[i].n/p];assert(j>=0&&j<i);edges.emplace_back(i,j);}
 }
 vector<I> losses(int q,const vector<int>& caps,const vector<I>& rejected,const vector<int>& unknown)const{
  I den=I(q)*q*q; vector<I> bad(v.size()); Z reject=0;
  for(int i=0;i<(int)v.size();i++){bool known=true;for(int p:unknown)if(v[i].n%p==0)known=false;bad[i]=known?rejected[v[i].n]:0;}
  for(int i=0;i<(int)v.size();i++)reject+=Z(v[i].hit)*bad[i];
  for(auto [i,j]:edges)bad[i]+=bad[j];
  vector<Z> clip(caps.size());
  for(int i=0;i<(int)v.size();i++){
   I a=den*v[i].divs-I(q-1)*bad[i];assert(a>=0);
   for(int k=0;k<(int)caps.size();k++)clip[k]+=Z(v[i].atom)*min(Z(caps[k])*a,Z(caps[k]-100)*den*(q-1));
  }
  vector<I> result;
  for(int k=0;k<(int)caps.size();k++){
   int c=caps[k];I cost=up(Z(first)*c,100LL*(q-1))-reject*c/(100*Z(den))-clip[k]/(100*Z(den)*(q-1));assert(cost>=0);result.push_back(cost);
  }
  return result;
 }
};
// W units 1e15; unsigned 128 still enough at this cutoff.
I cube(Z W,int q,int c){return up(W*4*c*c*c,2700*Z(c-100)*(c-100)*(q-1)*(q-1)*(q-1));}
Z nextW(Z W,int p,int c){Z a=W*c*(7LL*p*p-2*p+1),b=100*Z(p-1)*(p-1)*(p-1);return W+(a+b-1)/b;}
void print128(Z n){string t;do{t+=char('0'+n%10);n/=10;}while(n);reverse(t.begin(),t.end());cout<<t;}

vector<I> rejects(int q,int Y,int lim){
 I den=I(q)*q*q;vector<I> r(Y+1);
 for(I power=q;power<=den;power*=q){
   vector<bool> off(Y+1,false);
   for(int p:primes){if(p>lim)break;if(p==2||q%p==0)continue;
    int a=p-inv(2*(power%p)%p,p);
    for(int d=a;d<=Y;d+=p)if(2*power*d+1!=p)off[d]=true;
   }
   for(int d=1;d<=Y;d++)if(off[d])r[d]+=den/power;
 }
 return r;
}
struct DivisorLaw{
 static constexpr int H=8192;
 vector<I> m=vector<I>(H+1), cum=vector<I>(H+1), moment=vector<I>(H+1);
 I first=35*S/16;
 DivisorLaw(){
  ifstream f("SmoothSieveMoment.tsv");assert(f);
  int a,b,c,d,h,count=0;
  auto pow=[](int p,int e){Z r=1;while(e--)r*=p;return r;};
  while(f>>a>>b>>c>>d>>h){
   count++;I t=I(a+1)*(b+1)*(c+1)*(d+1);assert(0<h&&h<=t);
   Z den=pow(2,a+1)*pow(3,b+1)*pow(5,c+1)*pow(7,d+1);
   I mass=24*Z(S)/den;
   first-=mass*(t-h);if(h<=H)m[h]+=mass;
  }
  assert(count==84227&&first>0);prefix();
 }
 void prefix(){for(int k=1;k<=H;k++){cum[k]=cum[k-1]+m[k];moment[k]=moment[k-1]+m[k]*k;}}
 I cost(int q,int c)const{
  int t=min(H,int(I(c-100)*(q-1)/c));
  Z low=Z(moment[t])*c+Z(cum[H]-cum[t])*(c-100)*(q-1);
  return up(Z(first)*c,100LL*(q-1))-low/(100LL*(q-1));
 }
 void add(int p,int c){
  first=up(Z(first)*(100LL*(p-1)+c),100LL*(p-1));
  vector<I> next(H+1);
  for(int k=1;k<=H;k++)next[k]=Z(m[k])*(100LL*p-c)/(100LL*p);
  Z den=100*Z(p)*p,num=Z(c)*(p-1);
  for(int j=2;j<=H&&num*S>=den;j++,den*=p){
   for(int k=1;k<=H/j;k++)next[k*j]+=Z(m[k])*num/den;
  }
  m.swap(next);prefix();
 }
};

int main(int argc,char**argv){
 assert(argc==4);int B=atoi(argv[1]),Y=atoi(argv[2]),fixed=atoi(argv[3]);sieve();
 vector<pair<int,int>> axes{{2,100},{3,100},{5,100},{7,100}}, all;
 Z W=333*Z(S);
 for(int p:primes)if(p>=11&&p<=B)all.push_back({p,fixed});
 for(int p:primes)if(p>B&&(int)count_if(all.begin(),all.end(),[&](auto a){return a.first>B;})<2)all.push_back({p,150});
 int n=all.size();vector<vector<I>> sum(n,vector<I>(n));
 for(int q:primes){if(q<11)continue;if(q>B)break;
  auto r=rejects(q,Y,3001);
  I maxcost=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   auto vs=axes;Z moment=W;vector<int> unknown;
   for(int k:{i,j})if(q!=all[i].first&&(q!=all[j].first||k==i)){
     vs.push_back(all[k]);moment=nextW(moment,all[k].first,all[k].second);if(all[k].first>B)unknown.push_back(all[k].first);
   }
   State st(Y,vs);auto a=st.losses(q,vector<int>{fixed},r,unknown);
   I val=min(a[0],cube(moment,q,fixed));sum[i][j]+=val;maxcost=max(maxcost,val);
  }
  cout<<q<<" "<<maxcost<<endl;
 }
 I best=0;int bi=0,bj=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(sum[i][j]>best){best=sum[i][j];bi=i;bj=j;}
 cout<<"worst "<<all[bi].first<<" "<<all[bj].first<<" "<<best<<endl;
 Z mx=nextW(nextW(W,11,fixed),13,fixed);
 DivisorLaw law;law.add(11,fixed);law.add(13,fixed);
 I tail=0;for(int q:primes)if(q>B)tail+=min(cube(mx,q,150),law.cost(q,150));
 I extra=up(mx,Z(MAXQ-1)*(MAXQ-1));
 cout<<"tail "<<tail<<" extra "<<extra<<" total "<<best+tail+extra<<endl;
}
