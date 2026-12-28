#define DRIVER
#include "../fast_latest/block.cpp"
const U Y=10000000000ULL,D=1000000000000ULL;
void out(I a){if(a>=10)out(a/10);cout<<U(a%10);}
bool wheel(U n){
 for(U p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113})if(n%p==0)return n==p;
 return true;
}
U coef(U n,U q,U v){
 assert(I(n)*v*2*q+1<=UINT64_MAX);
 U f=2*n*v*q+1;
 if(n<=1000000/v)return src(n*v,q);
 return ((n<=100000000/v?pass(f):wheel(f))?ce(D,q):0)+ce(D,q*(q-1));
}
int main(){
 prepare();vector<U> v={1};for(int r:primes){if(r>=31)break;int k=v.size();for(int i=0;i<k;i++){U n=v[i];while(n<=Y/r){n*=r;v.push_back(n);}}}sort(v.begin(),v.end());
 int N=v.size();vector<pair<int,int>> ed;vector<U>tau(N,1),w(N,W/2);vector<int> bin(N);
 int caps[]={120,120,120,120,200,205,209,196,234,235};
 for(int j=0;j<10;j++){U p=primes[j],k=0;for(int i=0;i<N;i++){
 if(v[i]%p==0){while(v[k]<v[i]/p)k++;assert(v[k]*p==v[i]&&k<(U)i);ed.emplace_back(i,k);tau[i]+=tau[k];w[i]=I(w[i])*(p-1)*caps[j]/(p*120);}
 else w[i]=I(w[i])*(p*120-caps[j])/(p*120);
 }}
 I mt=0;for(int i=0;i<N;i++){w[i]/=v[i];mt+=I(w[i])*tau[i];U n=v[i];bin[i]=6*((n%2==0)+(n%4==0)+(n%8==0))+2*((n%3==0)+(n%9==0))+(n%5==0);}
 cout<<"states "<<N<<" edges "<<ed.size()<<" moment ";out(mt);cout<<endl;
 for(int q:primes){if(q<37)continue;if(q>251)break;U c=q==37?218:q<=59?223:q<=71?220:q<=89?215:q<=101?211:q<=127?204:q<=157?196:q<=181?190:q<=211?186:182;
 vector<U> A[3][3];int e2max=q==37?0:2;
 for(int b=0;b<=2;b++)for(int d=0;d<=e2max;d++){
  U u=(b==0?1:b==1?31:31*31)*(d==0?1:d==1?37:37*37);
  auto &x=A[b][d];x.resize(N);
  for(int i=0;i<N;i++)x[i]=coef(v[i],q,u);
  for(auto [i,k]:ed)x[i]+=x[k];
 }
 for(int b=0;b<=2;b++)for(int d=0;d<=e2max;d++){
  if(!b&&!d)continue;I pay[24]={};
  for(int i=0;i<N;i++){
   U x=0;for(int j=0;j<=b;j++)for(int k=0;k<=d;k++)x+=A[j][k][i];
   if(I(c)*x>I(c-100)*D)pay[bin[i]]+=ce(I(w[i])*(I(c)*x-I(c-100)*D),100*D);
  }
  cout<<"q "<<q<<" b "<<b<<" d "<<d<<" c "<<c;for(auto a:pay){cout<<" ";out(a);}cout<<endl;
 }
 }
}
