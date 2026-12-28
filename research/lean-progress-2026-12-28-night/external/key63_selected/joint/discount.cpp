#define DRIVER
#include "block.cpp"
int main(){
 prepare();
 const U Y=1000000000ULL;
 vector<int> cap={120,120,120,120,200,205,209,196,234,235,224,240,249,263,274,294,314,340,358,376,394};
 vector<I> omega(1<<cap.size(),0);omega[0]=W/2;
 for(int i=0;i<10;i++){
  U p=primes[i];
  for(int j=0;j<1<<i;j++){
   I v=omega[j];
   omega[j|1<<i]=v*cap[i]*(p-1)/(120*p);
   omega[j]=v*(120*p-cap[i])/(120*p);
  }
 }
 for(int i=10;i<int(cap.size());i++){
  U p=primes[i];
  vector<U> grid(1,1);
  for(int t=0;t<i;t++){
   U r=primes[t];int n=grid.size();
   for(int j=0;j<n;j++){U x=grid[j];while(x<=Y/r){x*=r;grid.push_back(x);}}
  }
  sort(grid.begin(),grid.end());
  const int N=grid.size();assert(N<63000000);
  vector<U> load(N);vector<unsigned> masks(N);
  #pragma omp parallel for schedule(dynamic,1024)
  for(int j=0;j<N;j++){
   U n=grid[j];unsigned mask=0;
   load[j]=min(A,(p-1)*src(n,p));
   for(int t=0;t<i;t++)if(n%primes[t]==0)mask|=1u<<t;
   masks[j]=mask;
  }
  for(int t=0;t<i;t++){
   U r=primes[t],k=0;
   for(int j=0;j<N;j++)if(masks[j]>>t&1u){
    U u=grid[j]/r;while(grid[k]<u)k++;
    assert(k<U(j)&&grid[k]==u&&load[j]<UINT64_MAX-load[k]);load[j]+=load[k];
   }
  }
  map<pair<int,int>,U> hist;
  for(int j=0;j<N;j++){
   U n=grid[j];I w=omega[masks[j]]/n;
   int r=12*((n%2==0)+(n%4==0)+(n%8==0))+4*((n%3==0)+(n%9==0))+2*(n%5==0)+(n%7==0);
   I m=I(load[j])*p/(A*(p-1));
   if(m*cap[i]<=p*(cap[i]-120))continue;
   assert(m<INT_MAX&&w<=W);
   U& z=hist[{r,int(m)}];assert(z<UINT64_MAX-w);z+=U(w);
  }
  for(auto [key,value]:hist)cout<<p<<" "<<key.first<<" "<<key.second<<" "<<value<<"\n";
  cout.flush();
  for(int j=0;j<1<<i;j++){
   I v=omega[j];assert(v<=~I(0)/(120*p*p));
   omega[j|1<<i]=v*cap[i]*(p-1)/(120*p);
   omega[j]=v*(120*p-cap[i])/(120*p);
  }
 }
}
