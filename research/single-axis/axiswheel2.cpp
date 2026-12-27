#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using Z=__uint128_t;
// smooth exponent box, 2,3,5,7: [0,20]x[0,12]x[0,8]x[0,6].
constexpr int W=15015,A=21,B=13,C=9,D=7,N=A*B*C*D,K=40;constexpr U S=1000000000000ULL;
Z powi(int p,int e){Z z=1;while(e--)z*=p;return z;}
U up(Z n,Z d){return (n+d-1)/d;}
int main(){
 Z den=powi(2,A)*powi(3,B)*powi(5,C)*powi(7,D);vector<Z>wt(N);Z box=0;
 int pw[4][21],p[]={2,3,5,7};for(int q=0;q<4;q++){pw[q][0]=1;for(int j=1;j<21;j++)pw[q][j]=pw[q][j-1]*p[q]%W;}
 vector<int>r(N);auto id=[](int a,int b,int c,int d){return ((a*B+b)*C+c)*D+d;};
 for(int a=0;a<A;a++)for(int b=0;b<B;b++)for(int c=0;c<C;c++)for(int d=0;d<D;d++){
  int i=id(a,b,c,d);wt[i]=Z(48)*powi(2,A-1-a)*powi(3,B-1-b)*powi(5,C-1-c)*powi(7,D-1-d);
  box+=wt[i]*(a+1)*(b+1)*(c+1)*(d+1);
  r[i]=pw[0][a]*pw[1][b]%W*pw[2][c]%W*pw[3][d]%W;
 }
 // E tau over four smooth primes =35/8, after parity half =35/16.
 assert(35*den>=8*box);
 Z tail=35*den-8*box; // denominator 8*den before parity
 vector<vector<U>> out(W);
 #pragma omp parallel for schedule(dynamic,8)
 for(int t=1;t<W;t++)if(gcd(t,W)==1){
  vector<int>v(N);
  for(int i=0;i<N;i++)v[i]=gcd(2*t*r[i]+1,W)==1;
  for(int a=0;a<A;a++)for(int b=0;b<B;b++)for(int c=0;c<C;c++)for(int d=1;d<D;d++){int i=id(a,b,c,d);v[i]+=v[i-1];}
  for(int a=0;a<A;a++)for(int b=0;b<B;b++)for(int c=1;c<C;c++)for(int d=0;d<D;d++){int i=id(a,b,c,d);v[i]+=v[i-D];}
  for(int a=0;a<A;a++)for(int b=1;b<B;b++)for(int c=0;c<C;c++)for(int d=0;d<D;d++){int i=id(a,b,c,d);v[i]+=v[i-C*D];}
for(int i=B*C*D;i<N;i++)v[i]+=v[i-B*C*D];
  vector<Z>cnt(N+1),sum(N+1);for(int i=0;i<N;i++){assert(0<=v[i]&&v[i]<=N);cnt[v[i]]+=wt[i];sum[v[i]]+=wt[i]*v[i];}
  for(int i=N-1;i>=0;i--){cnt[i]+=cnt[i+1];sum[i]+=sum[i+1];}
  out[t].resize(K+1);for(int k=0;k<=K;k++){assert(sum[k]>=Z(k)*cnt[k]);Z num=8*(sum[k]-Z(k)*cnt[k])+tail;out[t][k]=up(num*S,16*den);}
 }
 for(int t=1;t<W;t++)if(!out[t].empty()){cout<<t;for(U x:out[t])cout<<" "<<x;cout<<"\n";}
}
