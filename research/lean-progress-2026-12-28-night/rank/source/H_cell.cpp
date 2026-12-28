#define DRIVER
#include "block.cpp"
#include <omp.h>
static const U Y=100000000000000ULL;
static const U D=1000000000000ULL;
int main(){
 prepare();
 vector<U> v={1};
 for(int r:primes){
   if(r>=31)break;
   int k=v.size();
   for(int i=0;i<k;i++){U n=v[i];while(n<=Y/r){n*=r;v.push_back(n);}}
 }
 sort(v.begin(),v.end());
 int N=v.size();assert(N==4633644);
 vector<pair<int,int>> edges;
 vector<U> tau(N,1),weight(N,W/2);
 int c[]={120,120,120,120,200,205,209,196,234,235};
 for(int j=0;j<10;j++){
  U p=primes[j],h=0;
  for(int i=0;i<N;i++){
    if(v[i]%p==0){
      while(v[h]<v[i]/p)h++;
      assert(v[h]*p==v[i]&&h<(U)i);edges.emplace_back(i,h);
      tau[i]+=tau[h];assert(tau[i]<65536);
      weight[i]=I(weight[i])*(p-1)*c[j]/(p*120);
    }else weight[i]=I(weight[i])*(p*120-c[j])/(p*120);
  }
 }
 I mt=0,mt2=0;
 for(int i=0;i<N;i++){
  weight[i]/=v[i];
  mt+=I(weight[i])*tau[i];mt2+=I(weight[i])*tau[i]*tau[i];
 }
 assert(mt<=UINT64_MAX&&mt2/1000<=UINT64_MAX);
 cout<<"moments "<<U(mt)<<" "<<U(mt2/1000)<<endl;
 cerr<<"start "<<N<<" "<<edges.size()<<endl;
 vector<vector<uint16_t>> H(omp_get_max_threads(),vector<uint16_t>(N));
 #pragma omp parallel for schedule(dynamic,1)
 for(int r=1;r<105;r++)if(gcd(105,r)==1){
   vector<uint16_t> a(N); int b[105];
   for(int i=0;i<105;i++)b[i]=gcd(2*i*r+1,105)==1;
   for(int i=0;i<N;i++)a[i]=b[v[i]%105];
   for(auto [i,k]:edges)a[i]+=a[k];
   auto&d=H[omp_get_thread_num()];
   for(int i=0;i<N;i++)d[i]=max(d[i],a[i]);
 }
 vector<U> hist(65536); vector<U> bins(24*65536);
 vector<int> bi(N);
 for(int i=0;i<N;i++){
  U n=v[i];
  int a=(n%2==0)+(n%4==0)+(n%8==0),b=(n%3==0)+(n%9==0),d=(n%5==0);
  bi[i]=6*a+2*b+d;
 }
 for(int i=0;i<N;i++){
  int h=0;for(auto& d:H)h=max(h,int(d[i]));assert(h<=tau[i]);
  hist[h]+=weight[i]; bins[bi[i]*65536+h]+=weight[i];
 }
 for(int j=0;j<65536;j++)if(hist[j])cout<<"h "<<j<<" "<<hist[j]<<'\n';
 for(int b=0;b<24;b++)for(int h=0;h<65536;h++)if(bins[b*65536+h])cout<<"b "<<b<<" "<<h<<" "<<bins[b*65536+h]<<"\n";
 cout.flush();
}
