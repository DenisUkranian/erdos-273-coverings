vector<array<I,24>> extras;
void loadextra(){
 ifstream f("extra.tbl");int q;
 while(f>>q){
  assert(q>97);array<I,24> v;
  for(I&x:v){f>>x;assert(f&&x>=0);}
  extras.push_back(v);
 }
}
void extra(const array<int,720>&mask){
 if(extras.empty())return;
 auto X=compress(mask,0),Y=compress(mask,1);
 for(int u=0;u<F;u++){
  I sum=0;
  for(auto&h:extras){
   I best=0;
   for(auto &x:X)for(auto&y:Y){
    I z=0;for(int k=0;k<24;k++)z+=(D-max(wa[u]*x[k],wb[u]*y[k]))*h[k];
    best=max(best,z/D);
   }
   sum+=best;
  }
  byq[u][21]=sum;
 }
}
