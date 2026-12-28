#include "census.h"
#ifdef NDEBUG
#error assertions needed
#endif
struct Cell{U n;uint32_t h,t,m;};
int main(){
 init();vector<Cell>x;vector<int> P={2,3,5,7,11,17,19,23,29};
 U mx=1000000000000000ULL;
 x.push_back({1,1,1,0});
 for(U p:P){
  int end=x.size();unsigned bit=p<=7?0u:p==11?1u:p==17?4u:p==19?8u:p==23?16u:32u;
  for(int i=0;i<end;i++){auto v=x[i];
   for(int j=1;v.n<=mx/p;j++){v.n*=p;v.t=(j+1)*x[i].t;v.m|=bit;v.h=v.t;x.push_back(v);}
  }
 }
 sort(x.begin(),x.end(),[](Cell a,Cell b){return a.n<b.n;});
 int r=x.size();cout<<r<<endl;
 for(int i=0;i<N;i++){assert(X[i]==x[i].n);x[i].h=H[i];}
 for(U p:P){
  if(15015%p==0)continue;for(int i=N;i<r;i++)if(x[i].n%p==0){
   U v=x[i].n;int count=0;while(v%p==0){v/=p;count++;}
   int j=lower_bound(x.begin(),x.begin()+i,v,[](Cell a,U b){return a.n<b;})-x.begin();
   assert(x[j].n==v);x[i].h=min(x[i].h,x[j].h*(count+1));
  }
 }
 ofstream f("outside.bin",ios::binary);U h=0;
 for(int i=N;i<r;i++){h=max(h,U(x[i].h));f.write((char*)&x[i],20);}
 cout<<h<<endl;
}
