// The ten initial moduli and all additional ones used for the mask all divide 5040.
// For each of eight primes choose the best of 24 digit orders.
namespace extra {
constexpr int d=5040, stages=8;
int pos[d], original[d];
I price[d/2][stages];
int ix[d/2],modes;I unit[64][stages];
int radix[]={2,2,2,2,3,3,5,7},stride[8],sequences[24][8];
void load(){
 int strideNow=1;
 for(int k=7;k>=0;--k){stride[k]=strideNow;strideNow*=radix[k];}
 assert(strideNow==d);
 for(int x=0;x<d;++x){
  int c[]={x%2,x/2%2,x/4%2,x/8%2,x%3,x/3%3,x%5,x%7};
  for(int j=0;j<8;j++)pos[x]+=stride[j]*c[j];
  original[pos[x]]=x;
 }
 for(int i=0;i<d;i++)assert(pos[original[i]]==i);
 ifstream f("prices");
 for(auto& a:sequences){
   int seen=0;
   for(int& j:a){f>>j;assert(f&&0<=j&&j<8);seen|=1<<j;}
   assert(seen==255);
 }
 map<int,int> all;
 for(int x=0;x<d;x+=2){
   int g=gcd(x/2,d/2);
   if(!all.count(g))all.emplace(g,modes++);
   ix[pos[x]]=all.at(g);
 }
 assert(modes==48);
 for(int x=0;x<d;x+=2)for(I& w:price[pos[x]]){
   f>>w;assert(f&&0<=w&&w<=T*1000);
 }
 for(int i=0;i<d/2;++i)for(int j=0;j<stages;++j)unit[ix[i]][j]=price[i][j];
 for(int i=0;i<d/2;++i)for(int j=0;j<stages;++j)assert(unit[ix[i]][j]==price[i][j]);
}
I gain(int depth){
 array<unsigned char,d> live;
 for(int x=0;x<d;x++)live[pos[x]]=mask0[x%720];
 for(int j=0;j<depth;j++)if(d%branch[j]==0){
  assert(d%branch[j]==0&&chosen[j]>=0&&chosen[j]<branch[j]);
  for(int x=chosen[j];x<d;x+=branch[j])live[pos[x]]=0;
 }
 array<I,stages> best{};
 vector<array<int,48>> v[2];
 for(auto&seq:sequences){
  auto a=live;
  for(int j:seq){
   if(!j)continue; // Never move a cell between sides.
   int n=radix[j],l=stride[j];
   for(int r=0;r<d;r+=n*l)for(int i=r;i<r+l;i++){
    int cnt=0;
    for(int k=0;k<n;k++)cnt+=a[i+k*l];
    for(int k=0;k<n;k++)a[i+k*l]=(k<cnt);
   }
  }
  for(int k=0;k<2;k++){
   array<int,48> row{};
   for(int i=0;i<d/2;++i)if(!a[i+k*d/2])row[ix[i]]++;
   if(find(v[k].begin(),v[k].end(),row)==v[k].end())v[k].push_back(row);
  }
 }
 for(auto &x:v[0])for(auto &y:v[1]){
  array<I,stages> val{};
  for(int i=0;i<modes;i++){
   int miss=min(x[i],y[i]);
   for(int j=0;j<stages;j++)val[j]+=miss*unit[i][j];
  }
  for(int j=0;j<stages;j++)best[j]=max(best[j],val[j]);
 }
 I total=accumulate(best.begin(),best.end(),I(0));
 assert(total<T*1000);
 return total/1000000000;
}
map<array<int,7>,I> values;
Z originalNeed;
struct Reset{
 Z old;
 Reset(int i):old(need[0]){
  if(!i){values.clear();originalNeed=need[0];}
  // Both deductions start at the same unmodified target.
  if(i==4||i==9){
   array<int,7> key{};int n=0;
   for(int j=0;j<i;j++)if(d%branch[j]==0){assert(n<7);key[n++]=chosen[j]+1;}
   auto r=values.try_emplace(key,0);
   if(r.second){r.first->second=gain(i);}
   need[0]=min(need[0],originalNeed-Z(Q)*(T/1000000)*r.first->second);
  }
 }
 ~Reset(){need[0]=old;}
};
}
