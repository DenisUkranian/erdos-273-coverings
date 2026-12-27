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
}
