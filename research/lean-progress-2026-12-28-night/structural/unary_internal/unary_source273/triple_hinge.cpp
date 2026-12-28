#define DRIVER
#include "../fast_latest/block.cpp"
const U Y=10000000000ULL,D=1000000000000ULL;
void out(I a){if(a>=10)out(a/10);cout<<U(a%10);}
bool wheel(U n){
 for(U p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113})if(n%p==0)return n==p;
 return true;
}
U cap(U q){return q==31?212:q==37?218:q<=59?223:q<=71?220:q<=89?215:q<=101?211:q<=127?204:q<=157?196:q<=181?190:q<=211?186:182;}
U pc(U n,U p,U q,U r){
 U Q=p*q*r,V=(p-1)*(q-1)*(r-1);U f=2*n*Q+1;
 U a=(n<=1000000?pass(f):wheel(f))?ce(D,Q):0;
 return a+ce(I(D)*(Q-V),I(Q)*V);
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
 vector<array<U,3>> jobs;ifstream f("unary_source273/triple_jobs.txt");U p,q,r;while(f>>p>>q>>r)jobs.push_back({p,q,r});assert(jobs.size()==350);
 #pragma omp parallel for schedule(dynamic,1)
 for(int jj=0;jj<(int)jobs.size();jj++){
  auto [p,q,r]=jobs[jj];U c=cap(p)*cap(q)*cap(r);
  vector<U> x(N);for(int i=0;i<N;i++)x[i]=pc(v[i],p,q,r);for(auto [i,k]:ed)x[i]+=x[k];
  vector<pair<U,U>> vv[24];for(int i=0;i<N;i++)vv[bin[i]].emplace_back(x[i],w[i]);
  I pay[9][24]={};
  for(int h=0;h<24;h++){
   sort(vv[h].begin(),vv[h].end(),greater<pair<U,U>>());
   size_t pos=0;I ww=0,ss=0;
   for(int t=8;t>=1;t--){
    U T=D*t*5000; // threshold t/200; c*x > D*t*5000
    while(pos<vv[h].size()&&I(c)*vv[h][pos].first>T){auto [z,m]=vv[h][pos++];ww+=m;ss+=I(z)*m;}
    assert(I(c)*ss>=ww*T);pay[t][h]=ce(I(c)*ss-ww*T,1000000*D);
   }
  }
  #pragma omp critical
  {for(int t=1;t<=8;t++){cout<<"p "<<p<<" q "<<q<<" r "<<r<<" h "<<t*5;for(auto a:pay[t]){cout<<" ";out(a);}cout<<endl;}}
 }
}
