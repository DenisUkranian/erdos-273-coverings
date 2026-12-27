#include<bits/stdc++.h>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using I=long long; using Z=__int128_t;
constexpr I S=1LL<<56, N=40000000000LL;
I powm(I a,I b,I n){I z=1;for(;b;b>>=1,a=Z(a)*a%n)if(b&1)z=Z(z)*a%n;return z;}
vector<I>P;
bool prime(I m){
 for(I p:P){if(p*p>m)return true;if(m%p==0)return false;}
 if(powm(2,m-1,m)!=1)return false;
 I t=m-1;
 for(I p:P)if(t%p==0){
   while(t%p==0)t/=p;
   bool ok=0;
   for(I a=2;a<=48&&a<m;a++)if(powm(a,(m-1)/p,m)!=1&&powm(a,m-1,m)==1){ok=1;break;}
   if(!ok)return false;
 }
 return t==1;
}
using Cell=array<int,24>;
vector<Cell> maps;
struct Task{int idx;vector<int> v[2];};
vector<Task> T;
map<pair<int,int>,int> masks[24];
void load(){
 ifstream f("masks");int id;
 while(f>>id){
  Cell a;for(int&x:a){f>>x;assert(f&&x>=0&&x<=96);}
  assert(id==maps.size());maps.push_back(a);
 }
 ifstream g("pairs");
 while(g>>id){
  Task t;t.idx=id;
  for(auto&u:t.v){int k;g>>k;assert(k>=1);u.resize(k);for(int&x:u){g>>x;assert(g&&x>=0&&x<maps.size());}}
  for(int x:t.v[0])for(int y:t.v[1])for(int k=0;k<24;k++)masks[k].try_emplace(make_pair(maps[x][k],maps[y][k]),masks[k].size());
  T.push_back(move(t));
 }
 assert(T.size());
}
int shell(I n){return (n%2?0:n%4?1:n%8?2:3)+4*(n%3?0:n%9?1:2)+12*(n%5==0);}
vector<pair<I,I>> v={{1,S}};
vector<I> wt,own;
vector<pair<I,int>> rank1;
void build(int q){
 int h=v.size();I den=I(q)*q*q*q;
 wt.assign(h,0);rank1.clear();
 for(int i=0;i<h;i++){
  for(I x=q;x<=den;x*=q)if(prime(2*x*v[i].first+1))wt[i]+=3*den/x;
  if(wt[i])rank1.emplace_back(-10000000*wt[i]/v[i].first,i);
 }
 own=wt;sort(rank1.begin(),rank1.end());
}
template<class CB>void aggregate(int q,CB add){
 int h=v.size();
 for(int p:P)if(p<q){
  int j=0;
  for(int i=0;i<h&&v[i].first<=N/p;i++){
   I m=v[i].first*p;
   while(j<h&&v[j].first<m)j++;
   assert(j<h&&j>i&&v[j].first==m);
   wt[j]+=wt[i];add(i,j);
  }
 }
}
void grow(int q){
 int c=q<=7?2:3,h=v.size();
 for(int i=0;i<h;i++){
  auto [n,w]=v[i];
  for(I p=q;p<=N/n;p*=q)v.emplace_back(n*p,Z(w)*c*(q-1)/(2*p*q));
  v[i].second=Z(w)*(2*q-c)/(2*q);
 }
 sort(v.begin(),v.end());
}
