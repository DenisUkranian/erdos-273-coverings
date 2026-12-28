#include "census.h"
#ifdef NDEBUG
#error no asserts
#endif
const U V0=10000000000000000ULL;
const int J=10;
int fee(int q){return q<=61?165:q<=127?150:q<=331?135:q<=631?150:185;}
struct Data{U s[7][J+1][16]={};};
vector<Data> table(1022);
int main(){
 init();
 int len=countTo(300000);
 vector<U> mass(len);
 ifstream w("mass.bin",ios::binary);w.read((char*)mass.data(),8*len);assert(w);
 #pragma omp parallel for schedule(dynamic)
 for(int u=int(pr.size())-1;u>=0;u--){
  int q=pr[u];if(q>1021||u<3)continue;
  int c=fee(q);
  auto pure=countv(q,len,300000,55);
  for(int j=0;j<u;j++){
   int p=pr[j];
   U d[J+1]={V0};
   for(int i=0;i<u;i++)if(i!=j){
    U b=pr[i],g=fee(b);
    for(int a=J;a>=0;a--)d[a]=(I(d[a])*b*(100*b-g)+(a?I(d[a-1])*g*(b-1):0))/(100*b*b);
   }
   auto mixed=countv(U(q)*p,len,30000,50);
   for(int a=3;a<=min(J,u);a++){
    U prob=I(d[a-1])*fee(p)*(p-1)/(100ULL*p*p*a);
    if(!prob)continue;
    int y=1+a*(a+1)/2,r=(1<<a)-y;
    U m[7][16]={};
    for(int i=0;i<len;i++){
     int h=H[i];
     int x=(q-1)*(pure[i]+a*mixed[i])+(1+a+q*(y-1-a))*h;
     long long f0=16LL*q*((q-1)*(c-100)-c*y*h);
     long long f1=16LL*(q*(q-1)*(c-100)-c*x);
     if(f1<=0||f0>=f1)continue;
     for(int k=1;k<=6;k++){
      int div=16;long long den=1LL*q*c*k*r;
      int l=f0>0?f0/den:0,hi=min<long long>(div,f1/den);
      for(int b=l;b<hi;b++)m[k][b]+=mass[i];
     }
    }
    for(int k=1;k<=6;k++)for(int b=0;b<16;b++){
     assert(m[k][b]<=V0/2);
     table[q].s[k][a][b]+=I(m[k][b])*prob/V0;
    }
   }
  }
 }
 for(int q:pr)if(q<=1021&&q>41)for(int k=1;k<=6;k++)for(int j=3;j<=J;j++){
  cout<<q<<" "<<k<<" "<<j;
  for(auto z:table[q].s[k][j])cout<<" "<<z;
  cout<<'\n';
 }
}
