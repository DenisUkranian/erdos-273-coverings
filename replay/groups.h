struct Part{
 int q,first,last;
 Cost rest{};
 I top=0;
};
Part pp[22];
int owner[MAXV];
void separate(){
 ifstream f("separate.tbl");int id=0;
 pp[21].rest=fullAmp;
 for(int j=0;j<21;++j){
  auto &v=pp[j];int count;
  f>>v.q>>count;assert(f&&v.q==models[j].q&&count>=0);
  v.first=id;v.last=id+count;assert(v.last<=nv);
  for(int k=0;k<NC;k++){
    I d;f>>d;assert(f&&d>=0);v.top+=d;v.rest[k]=d;pp[21].rest[k]-=d;
  }
  for(;id<v.last;++id){
    owner[id]=j;
    for(int k=0;k<NC;++k){v.rest[k]-=book[id][k];assert(v.rest[k]>=0);}
  }
 }
 assert(id==nv);for(auto&r:routes)assert(owner[r.i]==owner[r.j]);
 for(I&v:pp[21].rest){assert(v>=0);v=max(0LL,v-21);pp[21].top+=v;}
 pp[21].first=pp[21].last=nv;
}
