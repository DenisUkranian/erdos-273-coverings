#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;using I=__uint128_t;
#ifdef NDEBUG
#error Assertions required
#endif
const U B=100,A=1000000000000ULL,F=1000000000000000ULL,W=1000000000000000000ULL,Q=4096;
U ce(I a,I b){assert(b&&a/b<UINT64_MAX);return a/b+(a%b!=0);}
vector<int> primes;
// Necessary primality test. Any false positives merely increase the loss.
bool pass(U n){
 for(U p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
  if(n%p==0)return n==p;
 U v=1,x=2;
 for(U k=n-1;k;k>>=1){if(k&1)v=I(v)*x%n;x=I(x)*x%n;}
 return v==1;
}
U src(U n,U q){
 U sum=0;U a=q;
 while(a<=A&&a<=1000000000000000000ULL/n){
   if(pass(2*n*a+1))sum+=ce(A,a);
   assert(a<=UINT64_MAX/q);a*=q;
 }
 assert(a/q<=UINT64_MAX/(q-1));
 sum+=ce(A,(a/q)*(q-1));
 return sum;
}
void prepare(){
 for(int p=2;p<=int(Q);p++){
  bool prime=1; for(int k=2;k*k<=p;++k)if(p%k==0)prime=false;
  if(prime)primes.push_back(p);
 }
}
