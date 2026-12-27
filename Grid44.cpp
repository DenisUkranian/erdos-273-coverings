#include<bits/stdc++.h>
#ifndef FAST
#define CROSSCHECK
#endif
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using I=long long;using Z=__int128_t;
constexpr int H=720,Q=381024000;constexpr I T=1000000000000LL;
struct Group{int m;I v;vector<int> a;};
struct Term{int m,r,sg;};
vector<Group> gs;
map<int,vector<int>> basis;
#ifndef GM
#define GM 1260
#endif
vector<int> branch={28,42,70,72,96,100,108,112,126,150,162,180,192,210,240,270,280,336,378,400,420,432,540,576,600,630,196,250,256,448,486,490,640,672,700,750,756,768,810,882,1008,1050,1152,1200};
vector<int> ids,levels;
vector<Term> steps;
const set<int> core={4,6,10,12,16,18,30,36,40,60};
I floorloss,goal;map<int,I> frozen,fr7;
int cap,depth,nodes;constexpr int F=1;
constexpr int wa[F]={1},wb[F]={1};
Z need[F],fixedfee[F];long long edges;
bool prime(I x){if(x<2)return false;for(I p=2;p*p<=x;p++)if(x%p==0)return false;return true;}
map<int,I> periods[53];
void init(){
 vector<I>v={1};for(int p:{2,3,5,7})for(int i=0;i<v.size();i++)if(v[i]*p<=10000000000LL)v.push_back(v[i]*p);
 map<int,I> weights;
 I tail=35*T/8;
 for(I n:v){
  tail-=T/n;
  I m=2*n;
  if(n==1||core.count(m)||!prime(m+1))continue;
  int g=gcd(m,I(Q));if(g>GM){
    int d=gcd(int(g),H),L=H,j=0;
    for(int a:branch){L=lcm(L,a); int e=gcd(g,L); if(e>GM)break;d=e;j++;}
    assert(j<=44);
    if(j>=4){
       I c=(T*d+m-1)/m;
       periods[j][d]+=c;weights[d]+=c;continue;
    }
   }
   if(g>GM){int d=gcd(m,I(H));frozen[d]+=(T*d+m-1)/m;int f=gcd(m,I(5040));fr7[f]+=(T*f+m-1)/m;continue;}
  weights[g]+=(T*g+m-1)/m;
 }
 assert((tail+1)/2==68392);
 floorloss=(tail+1)/2*Q;
 for(auto [m,w]:weights){assert(w<=2*T);gs.push_back({m,w,vector<int>(m)});}
 for(int g=1;g<=H;g++)if(H%g==0)basis[g].resize(g);
 int l=H;
 for(int m:branch){
  int i=0;while(i<gs.size()&&gs[i].m!=m)i++;
  assert(i<gs.size()&&gs[i].v>=T);
  ids.push_back(i);levels.push_back(gcd(m,l));l=lcm(l,m);assert(Q%l==0&&prime(m+1)&&!core.count(m)&&count(branch.begin(),branch.end(),m)==1);
 }
}
int inv(int a,int n){I x=1,y=0,t=n,b=a;while(t){I k=b/t;b-=k*t;swap(b,t);x-=k*y;swap(x,y);}assert(b==1);return x%n;}
Term cross(Term a,int m,int r){
 int g=gcd(a.m,m);
 if((r-a.r)%g)return {0,0,0};
 int k=m/g;I x=I((r-a.r)/g)*inv(a.m/g,k)%k;if(x<0)x+=k;
 return {a.m*k,a.r+int(a.m*x),-a.sg};
}
void alter(int start,int dir){
 for(auto&z:gs)if(z.v){
  for(int j=start;j<steps.size();j++){
   auto t=steps[j];
   int d=gcd(z.m,t.m),f=t.sg*dir*(Q/t.m/(z.m/d));
   for(int i=t.r%d;i<z.m;i+=d)z.a[i]+=f;
  }
 }
}
int chosen[52];
vector<int> mask0;
long long calls=0;
vector<pair<int,int>> fixed10;
void canonical(int i,int k,int m,bool *ok){
 fill_n(ok,k,true);
 for(int p:{2,3,5,7})for(int d=p; (m/2)%d==0;d*=p){
  assert(d<1261);
  int prev=d/p;
  for(int s=0;s<2;s++){
   bool used[1261]={};
   for(auto [g,b]:fixed10)if((b%2)==s && (g/2)%d==0)used[(b/2)%d]=1;
   for(int j=0;j<i;j++)if(chosen[j]%2==s&&(branch[j]/2)%d==0)used[(chosen[j]/2)%d]=1;
   for(int a=0;a<prev;a++){
    bool free=false;
    for(int t=a;t<d;t+=prev)if(!used[t]){
     if(free){for(int r=2*t+s;r<k;r+=2*d)ok[r]=false;}
     free=true;
    }
   }
  }
 }
}
#ifdef CROSSCHECK
void check_orbits(int i,int m,const bool *allow){
 // Rebuild the invariant of every residue directly, without the digit-pruning code.
 using Sig=array<unsigned short,60>;
 Sig sig[1261]={};
 for(int r=0;r<m;r++)sig[r][0]=r%2;
 int col=0;
 auto add=[&](int d,int b){
   ++col; int g=gcd(m,d)/2;
   if(g==1)return;
   static unsigned short tab[631][631]={};
   if(!tab[g][0])for(int j=0;j<g;j++)tab[g][j]=gcd(g,j);
   int a=(-b/2%g+g)%g;
   for(int r=b%2;r<m;r+=2){sig[r][col]=tab[g][a];a++;if(a==g)a=0;}
 };
 for(auto [d,b]:fixed10)add(d,b);
 for(int j=0;j<i;j++)add(branch[j],chosen[j]);
 assert(col<60);
 // Open addressing with comparisons of the full tuples.
 int where[2048]={};
 auto slot=[&](int r){
   unsigned a=7;
   for(int j=0;j<=col;j++)a=(a^sig[r][j])*16777619u;
   a&=2047;
   while(where[a]&&sig[where[a]-1]!=sig[r])a=(a+1)&2047;
   return a;
 };
 for(int r=0;r<m;r++)if(allow[r])where[slot(r)]=r+1;
 for(int r=0;r<m;r++)assert(where[slot(r)]);
}

#endif
struct Fees{
 Z before[F];
 bool active;
 Fees(int i):active(i==4){
  if(!active)return;
  copy_n(fixedfee,F,before);
  fill_n(fixedfee,F,0);
  int a[5040];
  for(int t=0;t<5040;t++)a[t]=mask0[t%720];
  for(int j=0;j<4;j++)for(int t=chosen[j];t<5040;t+=branch[j])a[t]=0;
  for(auto [d,v]:fr7){
    int b[2]={};
    for(int r=0;r<d;r++){
      int h=0;for(int t=r;t<5040;t+=d)h+=a[t];
      b[r%2]=max(b[r%2],h*(Q/5040));
    }
    for(int u=0;u<F;u++)fixedfee[u]+=Z(v)*max(wa[u]*b[0],wb[u]*b[1]);
  }
 }
 ~Fees(){if(active)copy_n(before,F,fixedfee);}
};
struct Last{
 int i; Z before[F];
 Last(int v):i(v){
  if(periods[i].empty())return;
  copy_n(fixedfee,F,before);
  for(auto&g:gs)if(auto it=periods[i].find(g.m);it!=periods[i].end()){
   auto c=it->second;
   assert(g.v>=c);g.v-=c;
   int h[2]={};
   for(int j=0;j<g.m;j++)h[j%2]=max(h[j%2],g.a[j]);
   for(int j=0;j<F;j++)fixedfee[j]+=Z(c)*max(h[0]*wa[j],h[1]*wb[j]);
  }
 }
 ~Last(){
   if(periods[i].empty())return;
   copy_n(before,F,fixedfee);
   for(auto&g:gs)if(auto it=periods[i].find(g.m);it!=periods[i].end())g.v+=it->second;
 }
};
#if defined(PARITY5040)
#include "Parity5040.cpp"
#elif defined(MASK5040)
#include "Mask5040.cpp"
#endif
bool dfs(int i,int live,int L0){
 #if defined(MASK5040) || defined(PARITY5040)
 extra::Reset reset(i);
 #endif
 Fees fee(i);Last end(i);
 if(++nodes>cap)return false;
 #ifdef DIAG
 if(nodes<=3 || nodes==200 || nodes==30000 || nodes%100000==0)cerr<<nodes<<" depth "<<i<<" terms "<<steps.size()<<" clock "<<double(clock())/CLOCKS_PER_SEC<<endl;
 #endif
 Z lo[F];for(int u=0;u<F;u++)lo[u]=Z(L0*wa[u]+(live-L0)*wb[u])*T-need[u]-fixedfee[u];
 int gap[F]={};
 for(auto &g:gs)if(g.v){
  int z[2]={},h[2]={};
  if(g.v<=T){
   for(int j=0;j<g.m;j+=2){z[0]=max(z[0],g.a[j]);z[1]=max(z[1],g.a[j+1]);}
  }else{
   assert(g.v<2*T);
   for(int j=0;j<g.m;j+=2)for(int t=0;t<2;t++){
     int v=g.a[j+t];
     if(v>=z[t])h[t]=z[t],z[t]=v;
     else h[t]=max(h[t],v);
   }
  }
  #ifdef CROSSCHECK
  int left=0,right=0;
  for(int j=0;j<g.m;j+=2){
   assert(0<=g.a[j]&&g.a[j]<=Q/g.m&&0<=g.a[j+1]&&g.a[j+1]<=Q/g.m);
   left+=g.a[j];right+=g.a[j+1];
  }
  assert(left==L0 && left+right==live);
  #endif
  for(int u=0;u<F;u++){
    int a=z[0]*wa[u],b=z[1]*wb[u],top=max(a,b);
    lo[u]-=Z(g.v)*top;
    if(g.v>T){
     int d=top-max({min(a,b),wa[u]*h[0],wb[u]*h[1]});
     if(i<depth&&g.m==branch[i])gap[u]=d;
     lo[u]+=Z(g.v-T)*d;
    }
  }
 }
 if(*max_element(lo,lo+F)>=0)return true;
 if(i==depth){
 #ifdef DIAG
 cerr<<"unresolved "<<i<<" residues";for(int j=0;j<i;j++)cerr<<" "<<chosen[j];cerr<<endl;
 for(int j=0;j<F;j++){Z gap=-lo[j];assert(gap>0);cerr<<wa[j]<<" "<<wb[j]<<" "<<I(gap*1000000000/(Z(1)*Q*T))<<" "<<I(need[j]/1-floorloss)<<endl;}
 #endif
 return false;
 }
 Group&g=gs[ids[i]];
 int m=g.m,k=g.m;
 vector<pair<int,int>> opts;
 int z[2]={};
 for(int r=0;r<k;r++)z[r%2]=max(z[r%2],g.a[r]);
 int pk=max(z[0],z[1]);
 bool allow[1261];canonical(i,k,m,allow);
 #ifdef CROSSCHECK
 check_orbits(i,m,allow);
 #endif
 for(int r=0;r<k;r++)if(allow[r]){
  bool good=true;
  for(int u=0;u<F;u++){
   int peak=max(wa[u]*z[0],wb[u]*z[1]);
   int diff=peak-(r%2?wb[u]:wa[u])*g.a[r];if(lo[u]+Z(T)*diff-Z(g.v-T)*(diff?gap[u]:0)>=0)good=false;
  }
  if(good)opts.emplace_back(-g.a[r],r);
 }
 if(!opts.size())return true;
 sort(opts.begin(),opts.end());assert(opts.size());
 g.v-=T;
 bool ok=true;
 for(auto [neg,r]:opts){
  chosen[i]=r;edges++;
  int start=steps.size();
  for(int j=0;j<start;j++){
    Term t=cross(steps[j],m,r);
    if(t.m)steps.push_back(t);
  }
  alter(start,1);ok=dfs(i+1,live+neg,L0+(r%2?0:neg));alter(start,-1);steps.resize(start);
  if(!ok||!pk)break;
 }
 g.v+=T;return ok;
}
int main(int argc,char**argv){
 assert(argc==4);
 init();
 #if defined(MASK5040) || defined(PARITY5040)
 extra::load();
 #endif
 cap=atoi(argv[1]);depth=atoi(argv[2]);assert(depth<=branch.size());
 vector<vector<int>> cases;int flag;string p;
 ifstream f("K/inst");while(f>>flag>>p){vector<int>x(10);for(auto&v:x)f>>v;cases.push_back(x);}
 int id;int done=0;I vn=0,ve=0;
 while(cin>>id){assert(0<=id&&id<(int)cases.size());
  vector<int> a(H,1);int j=0;
  fixed10.clear();steps={{1,0,1}};
  for(int m:core){
   int r=cases[id][j++];fixed10.emplace_back(m,r);for(int k=r;k<H;k+=m)a[k]=0;
   int u=steps.size();for(int t=0;t<u;t++){Term h=cross(steps[t],m,r);if(h.m)steps.push_back(h);}
  }
  int live=accumulate(a.begin(),a.end(),0)*(Q/H);
  for(auto&[d,b]:basis){fill(b.begin(),b.end(),0);for(int k=0;k<H;k++)b[k%d]+=a[k];}
  for(auto&g:gs){
   int d=gcd(g.m,H);auto&b=basis.at(d);
   for(int r=0;r<g.m;r++)g.a[r]=b[r%d]*(Q/lcm(g.m,H));
  }
  mask0=a;int cost=atoi(argv[3]);assert(cost>=60000&&cost<=165000);
  need[0]=1*(Z(Q)*(T/1000000)*cost+floorloss);
  fill_n(fixedfee,F,0);for(auto [d,v]:frozen){
   assert(H%d==0 && d%2==0);
   int h[2]={};
   for(int r=0;r<d;r++)h[r%2]=max(h[r%2],basis.at(d)[r]*(Q/H));
   for(int u=0;u<F;u++)fixedfee[u]+=Z(v)*max(wa[u]*h[0],wb[u]*h[1]);
  }
  int le=0;for(int r=0;r<H;r+=2)le+=a[r];
  nodes=0;edges=0;
  bool ok=dfs(0,live,le*(Q/H));;
  cout<<id<<" "<<ok<<" "<<nodes<<" "<<edges<<endl;
  done+=ok;vn+=nodes;ve+=edges;
 }
 cerr<<done<<" "<<vn<<" "<<ve<<" "<<calls<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 return 0;
}
