// The ten initial moduli and the four assigned ones all divide 5040.
// For each of four primes choose the best of 24 digit orders.
namespace extra {
constexpr int d=5040, stages=4;
int pos[d], original[d];
I price[d/2][stages];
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
 for(int x=0;x<d;x+=2)for(I& w:price[pos[x]]){
   f>>w;assert(f&&0<=w&&w<=T*1000);
 }
}
I gain(){
 array<unsigned char,d> live;
 for(int x=0;x<d;x++)live[pos[x]]=mask0[x%720];
 for(int j=0;j<4;j++){
  assert(d%branch[j]==0&&chosen[j]>=0&&chosen[j]<branch[j]);
  for(int x=chosen[j];x<d;x+=branch[j])live[pos[x]]=0;
 }
 array<I,stages> best{};
 for(auto&seq:sequences){
  auto a=live;
  for(int j:seq){
   int n=radix[j],l=stride[j];
   for(int r=0;r<d;r+=n*l)for(int i=r;i<r+l;i++){
    int cnt=0;
    for(int k=0;k<n;k++)cnt+=a[i+k*l];
    for(int k=0;k<n;k++)a[i+k*l]=(k<cnt);
   }
  }
  array<I,stages> val{};
  for(int i=0;i<d/2;i++)if(!a[i])for(int j=0;j<stages;j++)val[j]+=price[i][j];
  for(int j=0;j<stages;j++)best[j]=max(best[j],val[j]);
 }
 I total=accumulate(best.begin(),best.end(),I(0));
 assert(total<T*1000);
 return total/1000000000;
}
struct Reset{
 Z old;
 Reset(int i):old(need[0]){
  if(i==4)need[0]-=Z(Q)*(T/1000000)*gain();
 }
 ~Reset(){need[0]=old;}
};
}
