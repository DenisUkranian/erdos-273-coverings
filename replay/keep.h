vector<Model> strong;
void readstrong(){
 ifstream f("tree.tbl");int n,q;
 while(f>>q>>n){
  Model m;m.q=q;for(I &x:m.h)f>>x;m.a.resize(n);auto t=m.h;for(auto &v:m.a)for(int j=0;j<48;j++){f>>v[j];assert(v[j]>=0);t[j]-=v[j];}
  assert(*min_element(t.begin(),t.end())>=0&&f);strong.push_back(move(m));
 }
 assert(strong.size()==21);
}
using A48=array<int,48>;
vector<A48> cond(int side,int depth){
 unsigned char mask[5040];
 for(int j=0;j<5040;j++)mask[j]=mask0[j%720];
 for(int j=0;j<depth;j++){
  assert(5040%branch[j]==0);
  for(int r=chosen[j];r<5040;r+=branch[j])mask[r]=0;
 }
 static int idx[2520];static bool done=false;
 if(!done){for(int i=0;i<2520;i++)idx[i]=(i%8)+8*(i%9)+72*(i%5);done=true;}
 int vals[720]={};
 for(int i=0;i<2520;i++)vals[idx[i]]+=mask[2*i+side];
 for(int i=0;i<360;i++)if(vals[i]){vals[i]--;vals[i+360]=1;}
 vector<A48> res;
 array<int,3>perm={0,1,2};
 do{
  int v[720];copy(vals,vals+720,v);
  for(int j:perm){
    if(j==0)for(int i=0;i<720;i+=8)collapse<2,8>(v+i,1);
    if(j==1)for(int k=0;k<720;k+=72)for(int i=k;i<k+8;i++)collapse<3,9>(v+i,8);
    if(j==2)for(int a:{0,360})for(int i=0;i<72;i++)collapse<5,5>(v+a+i,72);
  }
  A48 val{};
  for(int i=0;i<48;i++){
   int a=i%4,b=i/4%3,c=i/12%2,t=i/24;int k=a+8*b+72*c+360*t;
   int z=array<int,4>{1,1,2,4}[a]*array<int,3>{1,2,6}[b]*array<int,2>{1,4}[c]*(t?1:6);
   assert(0<=v[k]&&v[k]<=z);val[23-i%24+t*24]=v[k]*(576/z);
  }
  if(find(res.begin(),res.end(),val)==res.end())res.push_back(val);
 }while(next_permutation(perm.begin(),perm.end()));
 return res;
}
struct BackAll{Z a[F];BackAll(){copy_n(need,F,a);}~BackAll(){copy_n(a,F,need);}};
void refine2(int depth,Z* lo){
 calls++;
 auto X=cond(0,depth),Y=cond(1,depth);
 constexpr int scale=576*25;
 vector<int> weights={0,1,2,3,4,5,6,7,8};
 for(int u:weights){
  I total=byq[u][21];
  for(int i=0;i<21;i++){
   auto&m=strong[i];I best=byq[u][i];
   for(auto &x:X)for(auto&y:Y){
    int dif[48],pos[48],neg[48],l=0,r=0;I z=0;
    for(int k=0;k<48;k++){
     int a=wa[u]*x[k],b=wb[u]*y[k];dif[k]=a-b;z+=(scale-max(a,b))*m.h[k];
     if(a>b)pos[l++]=k;if(a<b)neg[r++]=k;
    }
    if(l&&r)for(auto&v:m.a){
     I a=0,b=0;
     for(int j=0;j<l;j++){int k=pos[j];a+=dif[k]*v[k];}
     if(!a)continue;
     for(int j=0;j<r;j++){int k=neg[j];b-=dif[k]*v[k];}
     z+=min(a,b);
    }
    best=max(best,z/scale);
   }
   byq[u][i]=best;total+=best;
  }
  assert(total>=0&&total<S);
  Z ub=25*(Z(Q)*(T/1000000)*baseline-Z(total)*T*Q/S+floorloss);
  if(ub<need[u]){lo[u]+=need[u]-ub;need[u]=ub;}
  if(lo[u]>=0)return;
 }
}

