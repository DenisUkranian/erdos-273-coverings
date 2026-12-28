#include "census.h"
#ifdef NDEBUG
#error no assertions
#endif
constexpr int W=15015,L=5760,B=4096,K=18,M=13;
constexpr U S=U(1)<<59;
const U O=100000000000000;
using T=__int128_t;
string dest;
int units[L],id[W],ok[W];
U ceildiv(I a,I b){I v=(a+b-1)/b;assert(v<UINT64_MAX);return v;}
struct Pair{U a=0;U b=0;};
struct Line{
 Pair v[B+2];
 void add(int q,int c,int D,int y,U m){
  int t=(q-1)*(c-100)*y/(c*D)+1;if(t>B)return;
  U w=I(m)*c/(100*q);
  if(!w)return;
  U b=ceildiv(I(w)*(q-1)*(c-100)*y,c*D);
  assert(v[t].a<=UINT64_MAX-w&&v[t].b<=UINT64_MAX-b);v[t].a+=w;v[t].b+=b;
 }
 void finish(){
  I a=0,b=0,last=0;
  for(int i=1;i<=B;i++){a+=v[i].a;b+=v[i].b;I x=a*i-b;assert(x>=last&&x<=UINT64_MAX);v[i].a=U(x);last=x;}
 }
};
vector<Line> cyc;
vector<Line> prime;
U law[K+1],f[M+1],one[M+1][L],two[M+1][L];
T sh[B+2];I base[B+2];
int setting(int q){return q<=61?165:q<=127?150:q<=331?135:q<=631?150:185;}
int st=1021,en=4093;
void update(int q){
 int c=setting(q);
 int pm[L];
 for(int r=0;r<L;r++)pm[r]=id[units[r]*q%W];
 static I moment=S;
 if(q>st){
  int top=q<=en;
  if(top){pr.push_back(q);prime.emplace_back();}
  for(int k=0;k<=K;k++){
   int y=k*(k+1)/2, D=2*y+(top?1:2);
   for(int j=1;j<=2;j++){
    int a=c*D,b=(q-1)*(c-100)*(j==1&&!top?2:j);
    int h=b/a+1;if(h>B)continue;
    int num=j==1?1:y;
    I v=I(law[k])*num;U den=U(D)*100*(q-1);
    sh[h]+=ceildiv(v*(a*h-b),den);
    sh[h+1]+=ceildiv(v*(b-a*(h-1)),den);
   }
   if(top){
    prime.back().add(q,c,D,1,law[k]>2000000ULL?law[k]-2000000ULL:0);
    if(k<=M)for(int r=0;r<L;r++){
     assert(one[k][r]<=UINT64_MAX-two[k][r]); U t=one[k][r]+two[k][r];
     if(t)cyc[pm[r]].add(q,c,D,2,t);
    }
   }
  }
  sh[1]+=ceildiv(moment*c*191,I(100)*(q-1)*(I(1)<<38));
 }
 moment+=ceildiv(moment*c*3,100*(q-4));
 if(q<=en){
  U a=I(S)*(100*q-c)/(100*q),b=I(S)*c*(q-1)/(100ULL*q*q);
  for(int k=M;k>=1;k--){
   for(int r=0;r<L;r++){
    one[k][r]=(I(one[k][r])*a+I(one[k-1][r])*b)>>59;
    two[k][r]=(I(two[k][r])*a+I(two[k-1][r])*b)>>59;
   }
   for(int r=0;r<L;r++)two[k][pm[r]]+=I(one[k-1][r])*b>>59;
   one[k][id[q%W]]+=I(f[k-1])*b>>59;
   f[k]=(I(f[k])*a+I(f[k-1])*b)>>59;
  }
  f[0]=I(f[0])*a>>59;
 }
 for(int k=K;k>=0;k--){
  U x=ceildiv(I(law[k])*(100*q-c),100*q);
  I d=100*q;
  for(int j=1;j<=k;j++){
   if(d<(I(1)<<92))d*=q;
   U v=ceildiv(I(law[k-j])*c*(q-1),d);assert(x<=UINT64_MAX-v);x+=v;
  }
  law[k]=x;
 }
}
void wheel(int argc,char**argv){
 st=1021;en=16381;
 init();pr.clear();assert(*max_element(H.begin(),H.end())<=B);
 int a=0;for(int i=0;i<W;i++){if(gcd(i,W)==1){id[i]=a;units[a++]=i;}ok[i]=gcd(i+1,W)==1;}assert(a==L);
 vector<int>res;for(auto x:X)res.push_back(2*x%W);
 law[0]=f[0]=S;prime.reserve(1800);cyc.resize(L);
 for(int q=31;q<=65536;q++){
  bool p=true;for(int j=2;j*j<=q;j++)if(q%j==0){p=false;break;}
  if(p)update(q);
 }
 T d=0,t=0;for(int i=1;i<=B;i++){d+=sh[i];t+=d;base[i]=t;}
 cerr<<"law "<<clock()*1./CLOCKS_PER_SEC<<endl;
 vector<vector<I>>gain(omp_get_max_threads(),vector<I>(N));
 #pragma omp parallel for schedule(dynamic,8)
 for(int j=0;j<L+int(pr.size());j++){
  auto& l=j<L?cyc[j]:prime[j-L];l.finish();
  vector<V>v(N);
  if(j<L){
   int r=units[j];for(int i=0;i<N;i++)v[i]=ok[res[i]*r%W];
   zeta(v);
  }else v=countv(pr[j-L],N,50000,48);
  auto&gg=gain[omp_get_thread_num()];
  for(int i=0;i<N;i++){assert(v[i]<=H[i]);gg[i]+=l.v[H[i]].a-l.v[v[i]].a;}
 }
 ofstream out(dest+"/ext"+to_string(st)+".bin",ios::binary);
 for(int i=0;i<N;i++){
  I g=0;for(auto&f:gain)g+=f[i];assert(g<=base[H[i]]);
  U v=ceildiv((base[H[i]]-g)*O,S);
  out.write((char*)&v,8);
 }
 cerr<<"finish "<<clock()*1./CLOCKS_PER_SEC<<endl;out.close();assert(out);
}

void boost(int argc,char**argv){int first=1031,last=2053,minp=31,maxp=127;
 U bound=100000000000ULL;
 if(argc>1)first=atoi(argv[1]);if(argc>2)last=atoi(argv[2]);if(argc>3)minp=atoi(argv[3]);if(argc>4)maxp=atoi(argv[4]);if(argc>5)bound=atoll(argv[5]);
 assert(first>1021&&last<=4093&&minp>=31&&maxp<=1231);
 init();pr.clear();
 for(int p=31;p<=last;p++){bool prime=true;for(int t=2;t*t<=p;t++)if(p%t==0)prime=false;if(prime)pr.push_back(p);}
 vector<int>res;for(auto x:X)res.push_back(2*x%W);
 for(int r=0;r<W;r++)ok[r]=gcd(r+1,W)==1;
 int size=countTo(bound);
 vector<vector<I>>gain(omp_get_max_threads(),vector<I>(N));
 #pragma omp parallel for schedule(dynamic,1)
 for(int a=0;a<int(pr.size());a++){
  int p=pr[a];if(p<minp||p>maxp)continue;
  U m[M+1]={S};
  vector<V>h(size),g(size);
  auto&gg=gain[omp_get_thread_num()];
  for(int q:pr){
   int c=setting(q);
   if(q>=first&&q>p){
    Line l{};
    for(int k=1;k<=M;k++)l.add(q,c,k*(k+1)+1,2,m[k]);
    l.finish();
    int r=p*q%W;
    for(int i=0;i<size;i++){
      h[i]=ok[res[i]*r%W];g[i]=h[i];
      if(h[i]){
       assert(X[i]<=100000000000ULL);U w=X[i]*U(2*p*q)+1;
       for(int j=5;j<48;j++)if(w*tests[j].first<=tests[j].second){g[i]=0;break;}
       if(g[i]&&X[i]<10000)g[i]=probable(w);
      }
    }
    for(int t=0;t<10;t++)for(int e=sortedg[t];e<sortedg[t+1];e++){
     auto[i,j]=edges[e];if(i>=size)break;
     g[i]+=g[j];h[i]+=h[j];
    }
    for(int i=0;i<size;i++)gg[i]+=l.v[h[i]].a-l.v[g[i]].a;
   }
   for(int k=M;k>=0;k--){
    U z=p==q?0:I(m[k])*(100*q-c)/(100*q);
    I d=100*q;
    for(int j=1;j<=k&&d<(I(1)<<92);j++){
     d*=q;z+=I(m[k-j])*c*(q-1)/d;
    }
    m[k]=z;
   }
  }
  cerr<<p<<" at "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
 ofstream out(dest+"/boost"+to_string(first)+"_"+to_string(minp)+".bin",ios::binary);
 for(int i=0;i<N;i++){
  I g=0;for(auto&f:gain)g+=f[i];
  assert(g*O/S<=UINT64_MAX); U v=g*O/S;out.write((char*)&v,8);
 }
out.close();assert(out);
}

int main(int argc,char**argv){
 assert(argc==2||argc==7);dest=argv[1];if(argc==2)wheel(argc-1,argv+1);else boost(argc-1,argv+1);
}
