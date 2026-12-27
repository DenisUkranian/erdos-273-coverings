// Exact Lehmer prime counting. Inputs are powers-of-two subinterval endpoints.
#include <bits/stdc++.h>
using namespace std; using U=uint64_t; using I=int64_t;
constexpr int LIM=2000000, PHX=100000, PHA=100;
vector<int> ps,pi_(LIM+1); vector<bool> isp(LIM+1,true);
int ph[PHA][PHX]; unordered_map<U,U> memo;
U rt(U x,int k) {
 U lo=0,hi=1;
 auto le=[&](U a){__uint128_t z=1;for(int i=0;i<k;i++){z*=a;if(z>x)return false;}return true;};
 while(le(hi))hi*=2;
 while(hi-lo>1){U m=(lo+hi)/2;if(le(m))lo=m;else hi=m;}return lo;
}
U phi(U x,int a) {
 if(!a)return x;
 if(a<PHA && x<PHX)return ph[a][x];
 if(x==0)return 0;
 if(x<=(U)ps[a-1])return 1;
 if(x<=LIM && (U)ps[a-1]*ps[a-1]>x)return pi_[x]-a+1;
 return phi(x,a-1)-phi(x/ps[a-1],a-1);
}
U primepi(U x) {
 if(x<=LIM)return pi_[x];
 auto it=memo.find(x);if(it!=memo.end())return it->second;
 I a=primepi(rt(x,4)),b=primepi(rt(x,2)),c=primepi(rt(x,3));
 I sum=phi(x,a)+(b+a-2)*(b-a+1)/2;
 for(I i=a;i<b;i++){
  U w=x/ps[i];sum-=primepi(w);
  if(i<c){I l=primepi(rt(w,2));for(I j=i;j<l;j++)sum-=primepi(w/ps[j])-j;}
 }
 assert(sum>=0);return memo[x]=sum;
}
int main(int argc,char**argv){
 isp[0]=isp[1]=false;
 for(int i=2;i<=LIM;i++){if(isp[i]){ps.push_back(i);if((I)i*i<=LIM)for(I j=(I)i*i;j<=LIM;j+=i)isp[j]=false;}pi_[i]=ps.size();}
 for(int x=0;x<PHX;x++)ph[0][x]=x;
 for(int a=1;a<PHA;a++)for(int x=0;x<PHX;x++)ph[a][x]=ph[a-1][x]-ph[a-1][x/ps[a-1]];
 assert(primepi(1ULL<<20)==82025);assert(primepi(1ULL<<24)==1077871);
 int J=argc>1?atoi(argv[1]):34,div=argc>2?atoi(argv[2]):16;
 for(int j=20;j<J;j++){U n=1ULL<<j;U prev=primepi(n);for(int k=1;k<=div;k++){U e=n+n*k/div,p=primepi(e);cout<<j<<'\t'<<k<<'\t'<<n+n*(k-1)/div+1<<'\t'<<e<<'\t'<<p-prev<<'\t'<<p<<'\n';prev=p;}}
}
