#include <cassert>
#include <vector>
#include <iostream>
#include <cstdint>
#include <algorithm>
using namespace std;using Z=__uint128_t;using I=uint64_t;
constexpr I S=1000000000ULL, R=1000000000000000ULL;
Z up(Z a,Z b){assert(b>0);return a/b+(a%b!=0);}
Z mul(Z a,Z b){assert(b==0||a<=~Z(0)/b);return a*b;}
void out(Z n){string t;do{t+=char('0'+n%10);n/=10;}while(n);reverse(t.begin(),t.end());cout<<t;}
int main(){
 constexpr int N=1<<24;vector<bool> prime(N+1,true);prime[0]=prime[1]=false;
 for(int p=2;p<=N/p;p++)if(prime[p])for(int d=p*p;d<=N;d+=p)prime[d]=false;
 Z W=333*Z(S),sum=0;vector<Z> saved(25);I count=0;
 for(int p=2;p<=N;p++){
  if(prime[p])count++;
  if(p>7&&prime[p]){
   if(p>=1<<18)sum+=up(mul(2*W,R/S),Z(p-1)*(p-1)*(p-1));
   int c=p<=151?185:150;
   W+=up(mul(mul(W,c),7ULL*p*p-2*p+1),100*Z(p-1)*(p-1)*(p-1));
  }
  for(int e=18;e<=24;e++)if(p==(1<<e))saved[e]=sum;
 }
 assert(count==1077871);
 Z tail=up(mul(48*W,R/S),24*Z(N)*N);
 for(int e=18;e<=24;e++){cout<<e<<" ";out(sum-saved[e]);cout<<" ";out(tail);cout<<" ";out(sum-saved[e]+tail);cout<<endl;}
}
