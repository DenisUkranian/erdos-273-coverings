#define DRIVER
#include "../fast_latest/block.cpp"
const U Y=10000000000ULL,D=1000000000000ULL;
void out(I a){ if(a>=10)out(a/10);cout<<U(a%10); }
bool wheel(U n){
 for(U p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113})if(n%p==0)return n==p;
 return true;
}
U purecoef(U n,U q){
 if(n<=1000000)return src(n,q);
 U f=2*n*q+1;
 return ((n<=100000000?pass(f):wheel(f))?ce(D,q):0)+ce(D,q*(q-1));
}
U mixedcoef(U n,U q,U h){
 U m=q*h,f=2*n*m+1;
 bool ok=n<=10000000?pass(f):wheel(f);
 // first-first tested, all higher prime powers summed without sieve
 return (ok?ce(D,m):0)+ce(I(D)*(q+h-1),I(m)*(q-1)*(h-1));
}
int main(){
 prepare();vector<U> v={1};for(int r:primes){if(r>=31)break;int k=v.size();for(int i=0;i<k;i++){U n=v[i];while(n<=Y/r){n*=r;v.push_back(n);}}}sort(v.begin(),v.end());
 int N=v.size();vector<pair<int,int>> ed;vector<U> tau(N,1),w(N,W/2);
 int caps[]={120,120,120,120,200,205,209,196,234,235};
 for(int j=0;j<10;j++){U p=primes[j],k=0;for(int i=0;i<N;i++){
 if(v[i]%p==0){while(v[k]<v[i]/p)k++;assert(v[k]*p==v[i]&&k<(U)i);ed.emplace_back(i,k);tau[i]+=tau[k];w[i]=I(w[i])*(p-1)*caps[j]/(p*120);}
 else w[i]=I(w[i])*(p*120-caps[j])/(p*120);
 }}
 I mt[3]={};for(int i=0;i<N;i++){w[i]/=v[i];I t=tau[i];mt[0]+=I(w[i])*t;mt[1]+=I(w[i])*t*t;mt[2]+=I(w[i])*t*t*t;}
 cout<<"states "<<N<<" edges "<<ed.size()<<" moments ";for(auto a:mt){out(a);cout<<" ";}cout<<endl;
 for(int q:primes){if(q<37)continue;if(q>251)break;vector<U>P(N);for(int i=0;i<N;i++)P[i]=purecoef(v[i],q);for(auto [i,k]:ed)P[i]+=P[k];
 for(U h:{31,37}){if(q==h)continue;vector<U>M(N);for(int i=0;i<N;i++)M[i]=mixedcoef(v[i],q,h);for(auto [i,k]:ed)M[i]+=M[k];
 I m[3]={};for(int i=0;i<N;i++){
  U x=M[i];for(int j=0;j<3;j++){m[j]+=ce(I(w[i])*x,D);if(j<2)x=ce(I(x)*P[i],D);}
 }
 cout<<"q "<<q<<" h "<<h;for(auto a:m){cout<<" ";out(a);}cout<<endl;
 }}
}
