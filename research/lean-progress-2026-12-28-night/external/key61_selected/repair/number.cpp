#include<bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error no assertions
#endif
using U=uint64_t;using I=__uint128_t;
constexpr U V=100000000000000000ULL,L=1000000000000000ULL;
constexpr U K=220000000ULL;
constexpr U m0=43359107660616ULL;
vector<U> P,out;
bool sieve(int n){for(int i=2;i*i<=n;i++)if(n%i==0)return false;return n>1;}
U up(I a,I b){I t=(a+b-1)/b;assert(t<=UINT64_MAX);return t;}
int cap(U p){return p<=61?165:p<=127?150:p<=331?135:p<=631?150:185;}
bool test(U m){
 U z=m+1,x=2,y=1;for(int a:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(z%a==0)return false;
 for(U i=m;i;i>>=1){if(i&1)y=I(x)*y%z;x=I(x)*x%z;}
 return y==1;
}
void inner(int i,U m,U w,U lim){
 if(test(m))out.push_back(min(w,lim));
 int C[]={120,120,120,120,194,0,173,165,184,176};
 for(int j=i;j<10;j++){
  U p=P[j];if(p==13)continue;
  U z=up(I(w)*(m%p?C[j]:120),120*p);
  if(z>=K){assert(m<UINT64_MAX/p);inner(j,m*p,z,lim);}
 }
}
void step(int i,U m,U w,int k){
 if(k>=4)inner(0,m,up(I(w)*L,2*m0),w);
 for(int j=i;j<int(P.size());j++){
  U p=P[j],u=w;
  for(int r=0;r<max(1,4-k);r++)u=up(I(u)*185,100*p);
  if(u<K)break;
  u=up(I(w)*cap(p),100*p);
  U n=m;
  while(u>=K){
   assert(n<UINT64_MAX/p);n*=p;
   step(j+1,n,u,k+1);u=up(u,p);
  }
 }
}
int main(){
 for(U p=2;p<=131072;p++)if(sieve(p))P.push_back(p);
 assert(I(V)*185*185*185*185<I(K)*100000000*31*37*41*131072);
 step(10,2,V,0);sort(out.rbegin(),out.rend());
 U g;while(cin>>g){assert(g>0);
 U v=0;unsigned k=0;
 for(U t:out){if(v+t>=g)break;v+=t;k++;}
 if(k==out.size()){U d=(g-v-1)/K;v+=d*K;k+=d;}
 cout<<"cut "<<K<<" scale "<<V<<" listed "<<out.size()<<" first "<<out[0]<<" gap "<<g<<" insufficient "<<k<<" sum "<<v<<" required "<<k+1<<endl;}
}
