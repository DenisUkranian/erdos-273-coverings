#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using Z=__uint128_t;
constexpr U S=1000000000000ULL;constexpr int W=15015,K=40,LO=7,HI=29,NS=32;
U up(Z a,Z b){return (a+b-1)/b;}
int main(){
 vector<array<U,K+1>> F(W);vector<bool>valid(W);int t;ifstream f("axiswheel.tsv");while(f>>t){valid[t]=true;for(auto&v:F[t])f>>v;assert(f&&gcd(t,W)==1);}
 assert(count(valid.begin(),valid.end(),true)==5760);
 const int Q=1<<HI;
 vector<bool> comp((Q>>1)+1);
 for(int p=3;p<=Q/p;p+=2)if(!comp[p>>1])for(int64_t j=(int64_t)p*p;j<=Q;j+=2*p)comp[j>>1]=true;
 uint64_t total=1;
 for(int q=3;q<(1<<LO);q+=2)if(!comp[q>>1])total++;
 vector<int>cnt(W);
 for(int j=LO;j<HI;j++){
  array<U,K+1> cost{}, exponent{};
  int n=1<<j;
  for(int b=0;b<NS;b++){
   int lo=n+b*(n/NS)+1,hi=n+(b+1)*(n/NS);
   fill(cnt.begin(),cnt.end(),0);U count0=0;
   for(int q=lo|1;q<=hi;q+=2)if(!comp[q>>1]){assert(valid[q%W]);cnt[q%W]++;count0++;}
   total+=count0;
   for(int C=0;C<=K;C++){Z s=0;for(int t=1;t<W;t++)if(cnt[t])s+=Z(cnt[t])*F[t][C];
    cost[C]+=up(s,lo-C)+up(Z(count0)*35*S,Z(16)*(lo-C)*(lo-1));
    exponent[C]+=up(Z(count0)*C*S,lo-C);
   }
  }
  cout<<j<<" "<<total;for(int C=0;C<=K;C++)cout<<" "<<cost[C]<<" "<<exponent[C];cout<<"\n";
 }
 assert(total==28192750); // pi(2^29); verified independently by PrimeCount.cpp.
}
