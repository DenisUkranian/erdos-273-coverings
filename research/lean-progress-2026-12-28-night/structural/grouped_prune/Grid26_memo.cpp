#include<bits/stdc++.h>
#ifndef FAST
#define CROSSCHECK
#endif
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using I=long long;using Z=__int128_t;
constexpr int H=720,Q=907200;constexpr I T=1000000000000LL;
struct Group{int m;I v;vector<int> a;};
struct Term{int m,r,sg;};
vector<Group> gs;
map<int,vector<int>> basis;
#ifndef GM
#define GM 1260
#endif
vector<int> branch={28,42,70,72,96,100,108,112,126,150,162,180,192,210,240,270,280,336,378,400,420,432,540,576,600,630};
vector<int> ids,levels;
vector<Term> steps;
const set<int> core={4,6,10,12,16,18,30,36,40,60};
I floorloss,goal;map<int,I> frozen,fr7;
int cap,depth,nodes;constexpr int F=1;
constexpr int wa[F]={25},wb[F]={25};
Z need[F],fixedfee[F];long long edges;
bool prime(I x){if(x<2)return false;for(I p=2;p*p<=x;p++)if(x%p==0)return false;return true;}
map<int,I> periods[27];
void init(){
 vector<I>v={1};for(int p:{2,3,5,7})for(int i=0;i<v.size();i++)if(v[i]*p<=10000000000LL)v.push_back(v[i]*p);
 map<int,I> weights;
 I tail=35*T/8;
 for(I n:v){
  tail-=T/n;
  I m=2*n;
  if(n==1||(m<=60&&core.count(int(m)))||!prime(m+1))continue;
  int g=gcd(m,I(Q));if(g>GM){
    int d=gcd(int(g),H),L=H,j=0;
    for(int a:branch){L=lcm(L,a); int e=gcd(g,L); if(e>GM)break;d=e;j++;}
    assert(j<26);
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
int chosen[32];
vector<int> mask0;
long long calls=0;
ofstream traceText,traceOrbit,traceGroups;
int tracePath[53]={};
string zz(Z x){if(x==0)return "0";bool neg=x<0;if(neg)x=-x;string s;while(x){s.push_back('0'+x%10);x/=10;}if(neg)s.push_back('-');reverse(s.begin(),s.end());return s;}
template<typename V> void binout(ofstream &f,V v){f.write(reinterpret_cast<const char*>(&v),sizeof(V));}

vector<pair<int,int>> fixed10;
void canonical(int i,int k,int m,bool *ok){
 fill_n(ok,k,true);
 for(int p:{2,3,5,7})for(int d=p; (m/2)%d==0;d*=p){
  assert(d<631);
  int prev=d/p;
  for(int s=0;s<2;s++){
   bool used[631]={};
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
 using Sig=array<unsigned short,40>;
 Sig sig[631]={};
 for(int r=0;r<m;r++)sig[r][0]=r%2;
 int col=0;
 auto add=[&](int d,int b){
   ++col; int g=gcd(m,d)/2;
   if(g==1)return;
   static unsigned short tab[316][316]={};
   if(!tab[g][0])for(int j=0;j<g;j++)tab[g][j]=gcd(g,j);
   int a=(-b/2%g+g)%g;
   for(int r=b%2;r<m;r+=2){sig[r][col]=tab[g][a];a++;if(a==g)a=0;}
 };
 for(auto [d,b]:fixed10)add(d,b);
 for(int j=0;j<i;j++)add(branch[j],chosen[j]);
 assert(col<40);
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
 binout(traceOrbit,uint32_t(tracePath[i]));binout(traceOrbit,uint16_t(m));
 for(int r=0;r<m;r++){int rep=where[slot(r)]-1;assert(0<=rep&&rep<m&&allow[rep]);binout(traceOrbit,uint16_t(rep));}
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
#ifdef MASK5040
#include "Mask5040.cpp"
#endif

// Exact current projected counts; returned credits are unweighted T-scaled.
// For compulsory A residue r, conditional fee of group B on remaining live
// points is bounded by its top(/second) count after removing that A cylinder.
using Fee=I;
vector<int> gid(GM+1,-1);
long long lookGroups=0,lookPrunes=0,nodePrunes=0,pairPrunes=0;
struct Top2{int a=0,b=0;void add(int x){if(x>=a)b=a,a=x;else b=max(b,x);}};
Fee ub(const Group&g,Top2 z){return g.v<=T?g.v*z.a:T*z.a+(g.v-T)*z.b;}
Top2 tops(const Group&g){Top2 z;for(int a:g.a)z.add(a);return z;}

vector<unsigned char> alive0(Q);
int curPeriod=H,prefixPeriod[27];
long long literalQueries=0,literalCells=0;
int intersection(int l,int z){
 if(l<=GM&&gid[l]>=0&&gs[gid[l]].v)return gs[gid[l]].a[z];
 int d=gcd(l,curPeriod);
 if(d<=GM&&gid[d]>=0&&gs[gid[d]].v){int a=gs[gid[d]].a[z%d];assert(a%(l/d)==0);return a/(l/d);}
 int r=z%d,c=0;assert(Q%lcm(l,curPeriod)==0);++literalQueries;
 for(int t=r;t<curPeriod;t+=d)c+=alive0[t],++literalCells;
 return c*(Q/lcm(l,curPeriod));
}
vector<Fee> conditionalDrop(const Group&A,const Group&B){
 const int m=A.m,n=B.m,d=gcd(m,n),l=lcm(m,n);
 vector<vector<pair<int,int>>> by(d);
 vector<Top2> phase(d),outside(d);
 for(int s=0;s<n;s++){phase[s%d].add(B.a[s]);by[s%d].emplace_back(B.a[s],s);}
 vector<pair<int,int>> vals;vals.reserve(2*d);
 for(int i=0;i<d;i++){vals.emplace_back(phase[i].a,i);vals.emplace_back(phase[i].b,i);}
 partial_sort(vals.begin(),vals.begin()+min<int>(4,vals.size()),vals.end(),greater<pair<int,int>>());
 for(int i=0;i<d;i++)for(int j=0;j<min<int>(4,vals.size());j++)if(vals[j].second!=i)outside[i].add(vals[j].first);
 for(auto&v:by)sort(v.begin(),v.end(),greater<pair<int,int>>());
 Fee old=ub(B,tops(B));vector<Fee> ans(m);
 int k=n/d,iv=inv(m/d,k);
 for(int r=0;r<m;r++){
  Top2 z=outside[r%d];
  if(ub(B,z)==old)continue;
  for(auto [v,s]:by[r%d]){
    if(v<=(B.v<=T?z.a:z.b))break;
    I y=I((s-r)/d)*iv%k;if(y<0)y+=k;
    int x=r+m*y;assert(0<=x&&x<l&&x%m==r&&x%n==s);
    int c=intersection(l,x);assert(c>=0&&c<=v&&c<=A.a[r]);z.add(v-c);
  }
  ans[r]=old-ub(B,z);assert(ans[r]>=0);
 }
 ++lookGroups;return ans;
}
vector<Fee> ownD(const Group&A){
 assert(A.v>=T);Top2 z=tops(A);Fee old=ub(A,z);vector<Fee>D(A.m);
 for(int r=0;r<A.m;r++){
   int o=A.a[r]==z.a?z.b:z.a;
   D[r]=old-T*A.a[r]-(A.v-T)*o;assert(D[r]>=0);
 }
 return D;
}

bool horizonOK(int i,int K,const Group&B){
 for(int j=i+1;j<=26;j++)if(periods[j].count(B.m)&&prefixPeriod[j]%K)return false;
 return true;
}
long long futurePrunes=0,futureTests=0;
Fee futureLook(int i,Fee need){
 Fee best=0;
 // prioritize smaller future moduli; also sample the strongest compulsory groups.
 for(int j=i+1;j<depth;j++){
  auto&A=gs[ids[j]];
  int K=lcm(curPeriod,A.m);
  // Original projections that freeze before this enlarged period cannot
  // be conditionally recharged here; keep their OLD fee unchanged.
  auto D=ownD(A);
  // Use inexpensive exact lcm arrays; only when the quick top-residue
  // score could close, pay fuller all-group computation.
  vector<Fee> quick(A.m,0);
  int peak=int(max_element(A.a.begin(),A.a.end())-A.a.begin());
  Fee optimistic=0;
  // first evaluate only one legal residue (all residues, no orbit restriction).
  for(auto&B:gs)if(B.v&&B.m!=A.m&&horizonOK(i,K,B)){
    int l=lcm(A.m,B.m);if(l>GM||gid[l]<0||!gs[gid[l]].v)continue;
    auto&C=gs[gid[l]];Top2 z;int d=gcd(A.m,B.m);
    for(int s=0;s<B.m;s++)if(s%d!=peak%d)z.add(B.a[s]);
    for(int t=peak;t<l;t+=A.m){int s=t%B.m;int v=B.a[s]-C.a[t];assert(v>=0);z.add(v);}
    optimistic+=ub(B,tops(B))-ub(B,z);
  }
  // A cheap score is a lower bound (not upper). If it already closes
  // the top residue, evaluate the same exact restricted groups for all.
  // Always try first three future branches, too.
  if(optimistic<need && j>i+3)continue;
  ++futureTests;
  for(auto&B:gs)if(B.v&&B.m!=A.m&&horizonOK(i,K,B)){
    int l=lcm(A.m,B.m);if(l>GM||gid[l]<0||!gs[gid[l]].v)continue;
    auto dv=conditionalDrop(A,B);assert(!dv.empty());
    for(int r=0;r<A.m;r++)quick[r]+=dv[r];
  }
  Fee low=LLONG_MAX;for(int r=0;r<A.m;r++)low=min(low,D[r]+quick[r]);
  best=max(best,low);
  if(best>=need)return best;
 }
 return best;
}
struct Pedge{Fee save;int a,b;};
struct Grouped{
 vector<Fee> allDrop,conditional;Fee nodeSave=0;
 bool enabled;
 Grouped(int i,bool on):enabled(on){
   if(!on||i>=depth)return;
   auto&A=gs[ids[i]];allDrop.assign(A.m,0);conditional.assign(A.m,0);
   for(auto&B:gs)if(B.v&&A.m!=B.m){
     auto dv=conditionalDrop(A,B);if(dv.empty())continue;
     for(int r=0;r<A.m;r++)allDrop[r]+=dv[r];
   }
   auto D=ownD(A);nodeSave=LLONG_MAX;
   for(int r=0;r<A.m;r++)nodeSave=min(nodeSave,D[r]+allDrop[r]);
   if(i+1>=depth)return;
#ifdef GROUP_PAIRS
   vector<Pedge> ed;vector<vector<Fee>> first(depth);
   vector<vector<Fee>> pen(depth);
   for(int j=i;j<depth;j++)pen[j]=ownD(gs[ids[j]]);
   for(int j=i;j<depth;j++)for(int k=j+1;k<depth;k++){
      auto &B=gs[ids[j]],&C=gs[ids[k]];
      auto bc=conditionalDrop(B,C);if(bc.empty())continue;
      Fee v=LLONG_MAX;
      for(int r=0;r<B.m;r++)v=min(v,pen[j][r]+bc[r]);
      if(j==i)first[k]=bc;
      // Reverse orientation also valid; never add both.
      auto cb=conditionalDrop(C,B);
      if(!cb.empty()){
       Fee w=LLONG_MAX;
       for(int r=0;r<C.m;r++)w=min(w,pen[k][r]+cb[r]);v=max(v,w);
      }
      if(v>0)ed.push_back({v,j,k});
   }
   sort(ed.begin(),ed.end(),[](auto a,auto b){return a.save>b.save;});
   auto match=[&](int j,int k){uint32_t bits=0;if(j>=0)bits|=1u<<j;if(k>=0)bits|=1u<<k;Fee s=0;
     for(auto e:ed){uint32_t n=(1u<<e.a)|(1u<<e.b);if(!(bits&n))s+=e.save,bits|=n;}return s;};
   nodeSave=max(nodeSave,match(-1,-1));
   fill(conditional.begin(),conditional.end(),match(i,-1));
   for(int j=i+1;j<depth;j++)if(!first[j].empty()){
    Fee s=match(i,j);for(int r=0;r<A.m;r++)conditional[r]=max(conditional[r],first[j][r]+s);
   }
   for(int r=0;r<A.m;r++)allDrop[r]=max(allDrop[r],conditional[r]);
#endif
 }
};
struct Memo {
  Z fixed;
  array<unsigned short,26> path;
};
unordered_map<uint64_t,vector<Memo>> memo[27];
vector<uint64_t> hashWeight(Q);
uint64_t liveHash;
long long memoHits=0,memoFalse=0,zeroMerge=0;
uint64_t mix64(uint64_t x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
bool identical(int i,const Memo& v){
 // Full exact collision check on fundamental period. Hash is only an index.
 int R=prefixPeriod[i];
 for(int t=0;t<R;t++){
   bool b=mask0[t%H];
   if(b)for(int j=0;j<i;j++)if(t%branch[j]==v.path[j]){b=false;break;}
   if(b!=bool(alive0[t]))return false;
 }
 return true;
}
struct MemoRecord {
 int i; uint64_t hash;Z fixed;bool solved=false;
 MemoRecord(int i):i(i),hash(liveHash),fixed(fixedfee[0]){}
 ~MemoRecord(){if(!solved)return;Memo a;a.fixed=fixed;for(int j=0;j<i;j++)a.path[j]=chosen[j];memo[i][hash].push_back(a);}
};
bool dfs(int i,int live,int L0){
#ifdef MASK5040
 extra::Reset reset(i);
#endif
 Fees fee(i);Last end(i);
 if(++nodes>cap)return false;
 MemoRecord memoRec(i);
 if(auto it=memo[i].find(liveHash);it!=memo[i].end())for(auto &v:it->second)if(v.fixed>=fixedfee[0]){
    if(identical(i,v)){++memoHits;return true;}else ++memoFalse;
 }
 const int uid=nodes;tracePath[i]=uid;
 #ifdef DIAG
 if(nodes<=3 || nodes==200 || nodes==30000 || nodes%100000==0)cerr<<nodes<<" depth "<<i<<" terms "<<steps.size()<<" clock "<<double(clock())/CLOCKS_PER_SEC<<endl;
 #endif
 Z lo[F];for(int u=0;u<F;u++)lo[u]=Z(L0*wa[u]+(live-L0)*wb[u])*T-need[u]-fixedfee[u];
 const Z initialLo=lo[0];int gap[F]={};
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
    if(traceGroups.is_open()&&u==0){
      assert(top%wa[0]==0);binout(traceGroups,uint16_t(g.m));binout(traceGroups,uint64_t(g.v));binout(traceGroups,uint32_t(top/wa[0]));
      int second=g.v>T?max({min(a,b),wa[u]*h[0],wb[u]*h[1]}):0;assert(second%wa[0]==0);binout(traceGroups,uint32_t(second/wa[0]));
    }
    if(g.v>T){
     int d=top-max({min(a,b),wa[u]*h[0],wb[u]*h[1]});
     if(i<depth&&g.m==branch[i])gap[u]=d;
     lo[u]+=Z(g.v-T)*d;
    }
  }
 }
 if(traceGroups.is_open())binout(traceGroups,uint16_t(0));
 assert(need[0]%wa[0]==0&&fixedfee[0]%wa[0]==0&&(initialLo-lo[0])%wa[0]==0&&lo[0]%wa[0]==0);
 traceText<<"N "<<uid<<" "<<(i?tracePath[i-1]:0)<<" "<<i<<" "<<(i?chosen[i-1]:0)<<" "<<live<<" "<<L0<<" "<<zz(need[0]/wa[0])<<" "<<zz(fixedfee[0]/wa[0])<<" "<<zz((initialLo-lo[0])/wa[0])<<" "<<zz(lo[0]/wa[0])<<"\n";
 if(*max_element(lo,lo+F)>=0){traceText<<"L "<<uid<<"\n";memoRec.solved=true;return true;}
 if(i==depth){
  traceText<<"X "<<uid<<"\n";
 #ifdef DIAG
 cerr<<"unresolved "<<i<<" residues";for(int j=0;j<i;j++)cerr<<" "<<chosen[j];cerr<<endl;
 for(int j=0;j<F;j++){Z gap=-lo[j];assert(gap>0);cerr<<wa[j]<<" "<<wb[j]<<" "<<I(gap*1000000000/(Z(25)*Q*T))<<" "<<I(need[j]/25-floorloss)<<endl;}
 #endif
 return false;
 }
 Group&g=gs[ids[i]];curPeriod=prefixPeriod[i];
 #ifndef NO_GROUPED
 Grouped grouped(i,true);
 if(lo[0]+Z(wa[0])*grouped.nodeSave>=0){++nodePrunes;memoRec.solved=true;return true;}
 Fee need=I((-lo[0]+wa[0]-1)/wa[0]);
 if(futureLook(i,need)>=need){++futurePrunes;memoRec.solved=true;return true;}
 #else
 Grouped grouped(i,false);
 #endif
 int m=g.m,k=g.m;
 vector<pair<int,int>> opts;
 int z[2]={};
 for(int r=0;r<k;r++)z[r%2]=max(z[r%2],g.a[r]);
 int pk=max(z[0],z[1]);
 bool allow[631];canonical(i,k,m,allow);
 #ifdef CROSSCHECK
 check_orbits(i,m,allow);
 #endif
 for(int r=0;r<k;r++)if(allow[r]){
  bool good=true;
  for(int u=0;u<F;u++){
   int peak=max(wa[u]*z[0],wb[u]*z[1]);
   int diff=peak-(r%2?wb[u]:wa[u])*g.a[r];Z margin=lo[u]+Z(T)*diff-Z(g.v-T)*(diff?gap[u]:0);if(margin>=0)good=false;
   else if(grouped.enabled&&margin+Z(wa[u])*grouped.allDrop[r]>=0){good=false;++lookPrunes;}
   if(u==0){assert(peak%wa[0]==0&&gap[u]%wa[0]==0&&margin%wa[0]==0);traceText<<"R "<<uid<<" "<<r<<" "<<peak/wa[0]<<" "<<g.a[r]<<" "<<gap[u]/wa[0]<<" "<<g.v<<" "<<zz(margin/wa[0])<<" "<<int(good)<<"\n";}
  }
  if(good)opts.emplace_back(-g.a[r],r);
 }
 traceText<<"B "<<uid<<" "<<m<<" "<<pk<<" "<<opts.size()<<"\n";
 if(!opts.size()){memoRec.solved=true;return true;}
 sort(opts.begin(),opts.end());assert(opts.size());
 g.v-=T;
 bool ok=true,zeroDone=false;
 for(auto [neg,r]:opts){
  if(!neg&&zeroDone){++zeroMerge;continue;}
  chosen[i]=r;edges++;
  traceText<<"E "<<uid<<" "<<r<<" "<<(nodes+1)<<"\n";
  int start=steps.size();
  for(int j=0;j<start;j++){
    Term t=cross(steps[j],m,r);
    if(t.m)steps.push_back(t);
  }
  vector<int> removed;removed.reserve(-neg);
  for(int t=r;t<Q;t+=m)if(alive0[t])alive0[t]=0,liveHash^=hashWeight[t],removed.push_back(t);
  assert((int)removed.size()==-neg);
  alter(start,1);ok=dfs(i+1,live+neg,L0+(r%2?0:neg));alter(start,-1);steps.resize(start);
  for(int t:removed)alive0[t]=1,liveHash^=hashWeight[t];
  if(!neg&&ok)zeroDone=true;
  if(!ok||!pk)break;
 }
 g.v+=T;memoRec.solved=ok;return ok;
}
int main(int argc,char**argv){
 assert(argc==4);
 init();
 for(int t=0;t<Q;t++)hashWeight[t]=mix64(t);
 for(int j=0;j<(int)gs.size();j++)gid[gs[j].m]=j;
 prefixPeriod[0]=H;for(int j=0;j<26;j++)prefixPeriod[j+1]=lcm(prefixPeriod[j],branch[j]);
#ifdef MASK5040
 extra::load();
#endif
 cap=atoi(argv[1]);depth=atoi(argv[2]);assert(depth<=branch.size());
 #ifdef SAVE_TRACE
 traceText.open("smooth_trace.tsv");traceOrbit.open("smooth_orbits.bin",ios::binary);traceGroups.open("smooth_groups.bin",ios::binary);assert(traceText&&traceOrbit&&traceGroups);
 #endif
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
  mask0=a;liveHash=0;for(auto &x:memo)x.clear();memoHits=0;memoFalse=0;zeroMerge=0;for(int t=0;t<Q;t++){alive0[t]=a[t%H];if(alive0[t])liveHash^=hashWeight[t];}int cost=atoi(argv[3]);if(!cost){cin>>cost;assert(cin);}assert(cost>=60000&&cost<=1000000);
  need[0]=25*(Z(Q)*(T/1000000)*cost+floorloss);
  fill_n(fixedfee,F,0);for(auto [d,v]:frozen){
   assert(H%d==0 && d%2==0);
   int h[2]={};
   for(int r=0;r<d;r++)h[r%2]=max(h[r%2],basis.at(d)[r]*(Q/H));
   for(int u=0;u<F;u++)fixedfee[u]+=Z(v)*max(wa[u]*h[0],wb[u]*h[1]);
  }
  int le=0;for(int r=0;r<H;r+=2)le+=a[r];
  nodes=0;edges=0;lookPrunes=0;nodePrunes=0;lookGroups=0;literalQueries=0;literalCells=0;futurePrunes=0;futureTests=0;
  traceText<<"ROOT "<<id<<" "<<depth<<" "<<cost<<"\n";
  bool ok=dfs(0,live,le*(Q/H));;
  traceText<<"END "<<id<<" "<<ok<<" "<<nodes<<" "<<edges<<"\n";traceText.flush();traceOrbit.flush();traceGroups.flush();
  cout<<id<<" "<<ok<<" "<<nodes<<" "<<edges<<" "<<nodePrunes<<" "<<lookPrunes<<" "<<lookGroups<<" "<<literalQueries<<" "<<literalCells<<" "<<futurePrunes<<" "<<futureTests<<" "<<memoHits<<" "<<memoFalse<<" "<<zeroMerge<<endl;
  done+=ok;vn+=nodes;ve+=edges;
 }
 cerr<<done<<" "<<vn<<" "<<ve<<" "<<calls<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 return 0;
}
