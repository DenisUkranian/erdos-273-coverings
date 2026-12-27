struct Model{
 int q; array<I,48> h{}; vector<array<I,48>> a;
};
vector<Model> models;
static constexpr int D=96*25;
void load(){
 ifstream f("core.tbl");
 int n,q;while(f>>q>>n){
   Model m;m.q=q;for(int j=0;j<24;j++)f>>m.h[j];m.a.resize(n);
   auto t=m.h;for(auto &v:m.a)for(int j=0;j<24;j++){f>>v[j];assert(v[j]>=0);t[j]-=v[j];}
   assert(*min_element(t.begin(),t.end())>=0&&f);models.push_back(move(m));
 }
 assert(models.size()==21);
}
using Cell=array<int,24>;
template<int p,int n>void collapse(int*x,int b){
 int mx=n;int a[12];for(int j=0;j<n;j++)a[j]=x[j*b];
 int l=0;while(mx>1){int v=*max_element(a,a+mx);x[b*l++]=v;mx/=p;
 for(int i=mx;i<mx*p;i++)a[i%mx]+=a[i];}x[b*l]=a[0];
 for(int i=l;i>0;i--)x[b*i]-=x[b*(i-1)];
}
vector<Cell> compress(const array<int,720>&mask,int side){
 int vals[360];
 for(int i=0;i<360;i++)vals[(i%8)+8*(i%9)+72*(i%5)]=mask[2*i+side];
 vector<Cell> res;
 array<int,3>perm={0,1,2};
 do{
   int v[360];copy(vals,vals+360,v);
   for(int j:perm){
     if(j==0)for(int i=0;i<360;i+=8)collapse<2,8>(v+i,1);
     if(j==1)for(int k=0;k<360;k+=72)for(int i=k;i<k+8;i++)collapse<3,9>(v+i,8);
     if(j==2)for(int i=0;i<72;i++)collapse<5,5>(v+i,72);
   }
   Cell val{};
   for(int i=0;i<24;i++){
    int a=i%4,b=i/4%3,c=i/12;
    int k=a+8*b+72*c;
    int z=array<int,4>{1,1,2,4}[a]*array<int,3>{1,2,6}[b]*array<int,2>{1,4}[c];
    assert(0<=v[k]&&v[k]<=z);val[23-i]=v[k]*(96/z);
   }
   if(find(res.begin(),res.end(),val)==res.end())res.push_back(val);
 }while(next_permutation(perm.begin(),perm.end()));
 return res;
}
void improve(array<int,720>&mask){
 auto X=compress(mask,0),Y=compress(mask,1);
 for(int u=0;u<F;u++){
  I total=byq[u][21];
  for(int i=0;i<21;i++){
   auto&m=models[i];I best=byq[u][i];
   for(auto &x:X)for(auto &y:Y){
    int dif[24],pos[24],neg[24],l=0,r=0;I z=0;
    for(int k=0;k<24;k++){
     int a=wa[u]*x[k],b=wb[u]*y[k];dif[k]=a-b;z+=(D-max(a,b))*m.h[k];
     if(a>b)pos[l++]=k;if(a<b)neg[r++]=k;
    }
    if(l&&r)for(auto&v:m.a){
     I a=0,b=0;
     for(int j=0;j<l;j++){int k=pos[j];a+=dif[k]*v[k];}
     if(!a)continue;
     for(int j=0;j<r;j++){int k=neg[j];b-=dif[k]*v[k];}
     z+=min(a,b);
    }
    best=max(best,z/D);
   }
   byq[u][i]=best;total+=best;
  }
  assert(total>=0&&total<S);
 }
}
