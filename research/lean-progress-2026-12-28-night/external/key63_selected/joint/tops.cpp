#define DRIVER
#include "block.cpp"
int main(){
 prepare();U low[48];for(U &a:low){cin>>a;assert(a<=115200);}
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
  vector<U> costs=load,z(N);for(int j=0;j<N;j++)z[j]=grid[j]>=100000?load[j]:0;
  for(int t=0;t<i;t++){
   U r=primes[t],k=0;
   for(int j=0;j<N;j++)if(masks[j]>>t&1u){
    U u=grid[j]/r;while(grid[k]<u)k++;
    assert(k<U(j)&&grid[k]==u&&load[j]<UINT64_MAX-load[k]);load[j]+=load[k];z[j]+=z[k];
   }
  }
  vector<I> cost(N);U c=cap[i];
  for(int j=0;j<N;j++){
   U n=grid[j];I w=omega[masks[j]]/n;
   int r=12*((n%2==0)+(n%4==0)+(n%8==0))+4*((n%3==0)+(n%9==0))+2*(n%5==0)+(n%7==0);
   I f=I(load[j])*c,b=A*(p-1)*(c-120);
   if(f>b&&z[j]){
    I ww=w*low[r]/115200;
    assert(ww<=(~I(0))/(f-b));
    cost[j]=min(ww*c,ww*(f-b)/z[j]);
   }
  }
  for(int t=i-1;t>=0;t--){
   U r=primes[t];int k=N-1;
   for(int j=N-1;j>=0;j--)if(masks[j]>>t&1u){
    U u=grid[j]/r;while(grid[k]>u)k--;
    assert(k>=0&&k<j&&grid[k]==u&&cost[k]<=~I(0)-cost[j]);cost[k]+=cost[j];
   }
  }
  vector<U> values;
  for(int j=0;j<N;j++)if(grid[j]>=100000&&cost[j]&&costs[j]){
   assert(cost[j]<=~I(0)/costs[j]);
   I v=cost[j]*costs[j]/(120*A*(p-1)*1000);
   assert(v<=UINT64_MAX);if(v)values.push_back(U(v));
  }
  cout<<p;
  for(U w:{1,2,5,10,20,50,100,200,500,1000,2000,5000,10000,20000,50000,100000,200000,500000,1000000,2000000,5000000,10000000,20000000,50000000}){
   U value=0;
   for(U v:values){assert(value<=UINT64_MAX-w);value+=min(v,w);}
   cout<<" "<<value;
  }
  cout<<endl;
  for(int j=0;j<1<<i;j++){
   I v=omega[j];assert(v<=~I(0)/(120*p*p));
   omega[j|1<<i]=v*cap[i]*(p-1)/(120*p);
   omega[j]=v*(120*p-cap[i])/(120*p);
  }
 }
}
