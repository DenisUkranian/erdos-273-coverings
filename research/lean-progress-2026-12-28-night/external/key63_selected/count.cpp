// Independent prime counts at the boundaries used by finite_core.py.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cmath>
using namespace std;
using U=uint64_t;
U pi(U n){
 U s=sqrt(n);
 assert(s*s<=n && n<(s+1)*(s+1));
 vector<U> a(s+1),b(s+1);
 for(U i=1;i<=s;i++){a[i]=i-1;b[i]=n/i-1;}
 for(U p=2;p<=s;p++){
  if(a[p]==a[p-1])continue;
  U h=a[p-1],pp=p*p;
  for(U i=1;i<=s && i<=n/pp;i++){
   U v=n/(i*p);
   b[i]-=(v<=s?a[v]:b[i*p])-h;
  }
  for(U i=s;i>=pp;i--)a[i]-=a[i/p]-h;
 }
 return b[1];
}
int main(){
 U c=pi(1ULL<<20);
 for(U j=20;j<=32;j++)for(U i=1;i<=16;i++){
  U b=1ULL<<j,u=b+i*(b/16),v=pi(u);
  cout<<j<<'\t'<<i<<'\t'<<u-b/16+1<<'\t'<<u<<'\t'<<v-c<<'\t'<<v<<'\n';
  c=v;
 }
}
