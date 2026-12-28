#define DRIVER
#include "block.cpp"
int main(){
 prepare();
 const U Y=10000000000000ULL;
 vector<int> cap={120,120,120,120,200,205,209,196,234,235,224,240,249,263,274,294,314,340,358,376,394};
 vector<U> grid;grid.reserve(90000000);grid.push_back(1);
 // The rounded factor of the weight depends only on which primes divide n.
 vector<I> omega(1<<cap.size(),0);omega[0]=W/2;
 for(int i=0;i<int(cap.size());i++){
  U p=primes[i];
  assert(U(cap[i])>=120&&U(cap[i])<120*p);
  if(i>=20){
   sort(grid.begin(),grid.end());
   const int N=grid.size();assert(N<90000000);
   vector<U> load(N);
   vector<unsigned> masks(N);
   I disc=0;
   for(int j=0;j<N;j++){
    U n=grid[j],b=W/2;unsigned mask=0;
    U v=min(A,(p-1)*src(n,p));load[j]=v;
    for(int t=0;t<i&&n>1;t++){
     U r=primes[t];
     if(n%r==0){
      mask|=1u<<t;
      do{b/=r;n/=r;}while(n%r==0);
      b=I(b)*cap[t]/120;
     }
    }
    assert(n==1);
    masks[j]=mask;
    if(v<A)disc+=I(b)*(A-v);
   }
   for(int t=0;t<i;t++){
    U r=primes[t],k=0;
    for(int j=0;j<N;j++)if(masks[j]>>t&1u){
      U u=grid[j]/r;while(grid[k]<u)k++;
      assert(k<U(j)&&grid[k]==u&&load[j]<UINT64_MAX-load[k]);load[j]+=load[k];
    }
   }
   I known=0,a[48]={};U c=cap[i];
   for(int j=0;j<N;j++){
    U n=grid[j];I w=omega[masks[j]]/n;
    assert(w<=W);known+=w*load[j];
    assert(load[j]<=UINT64_MAX/c);
    U f=c*load[j];
    if(f>A*(p-1)*(c-120)){
     int r=12*((n%2==0)+(n%4==0)+(n%8==0))+4*((n%3==0)+(n%9==0))+2*(n%5==0)+(n%7==0);
     I term=w*(f-A*(p-1)*(c-120));assert(a[r]<=~I(0)-term);a[r]+=term;
    }
   }
   assert((known+disc)/A<=UINT64_MAX);
   cout<<p<<" "<<N<<" "<<c<<" "<<U((known+disc)/A);
   for(I v:a)cout<<" "<<ce(v,120*A*(p-1)*(W/F));
   cout<<endl;
  }
  if(i+1==int(cap.size()))break;
  for(int j=0;j<1<<i;j++){
   I v=omega[j];assert(v<=~I(0)/(120*p*p));
   omega[j|1<<i]=v*cap[i]*(p-1)/(120*p);
   omega[j]=v*(120*p-cap[i])/(120*p);
  }
  int n=grid.size();
  for(int j=0;j<n;j++){U x=grid[j];while(x<=Y/p){x*=p;assert(grid.size()<90000000);grid.push_back(x);}}
 }
}
