// An exact upper bound on all losses after the 7-smooth stage.
// See GAP.md. Integer arithmetic only. No data files are used.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using I = int64_t;
using Z = __int128_t;
constexpr I S = 100000000000000LL;
constexpr int W = 15015, D = 220000, T = 20000, N = 20000000;
I up(Z x, Z y) {
    assert(x >= 0 && y > 0);
    Z v = (x+y-1)/y;
    assert(v < (Z(1)<<62));
    return I(v);
}
vector<int> primes, residues;
vector<I> H(W), exactH(T+1);
bool extended=false, special=false;
void sieve(){
    vector<bool> a(N+1,true);
    for(int p=2;p<=N;p++) if(a[p]){
        primes.push_back(p);
        if(p<=N/p) for(int m=p*p;m<=N;m+=p) a[m]=false;
    }
    for(int i=1;i<W;i++) if(gcd(i,extended ? 105 : W)==1) residues.push_back(i);
    assert(residues.size()==(extended ? 6864 : 5760));
}
bool keep(I m){
    for(I p:primes){
        if(p*p>m || p>5000) return true;
        if(m%p==0) return false;
    }
    return true;
}
void diagonal(){
    // Drop every d <= D first, then restore only allowed indices.
    vector<int> d{1};
    for(int p:{2,3,5,7})
        for(size_t i=0;i<d.size();i++) if(d[i]*p<=D) d.push_back(d[i]*p);
    sort(d.begin(),d.end());
    int k=d.size();
    assert(k<1500 && adjacent_find(d.begin(),d.end())==d.end());
    vector<vector<I>> K(k,vector<I>(k));
    vector<I> cross(k);
    I empty=105*S/4;
    for(int i=0;i<k;i++){
        int x=d[i];
        I a=1,b=1;
        for(int p:{2,3,5,7}){
            int e=0;
            while(x%p==0) {x/=p;e++;b*=p;}
            a*=(e+1)*(p-1)+1;b*=p-1;
        }
        assert(x==1);
        I u=0,v=0;
        for(int j=0;j<k;j++){
            I m=2*lcm(I(d[i]),I(d[j]));
            K[i][j]=up(S,m);
            u+=K[i][j];v+=S/m;
        }
        empty+=u-I(Z(S)*a/b);
        cross[i]=up(Z(S)*a,b)-2*v;
        assert(cross[i]>=0);
    }
    assert(empty>=0);
    auto calc=[&](int n,bool wheel) {
        vector<int> c;
        I z=empty;
        for(int i=0;i<k;i++){
            I m=2LL*n*d[i]+1;
            if(wheel ? gcd(m,I(W))==1 : keep(m)) {
                z+=cross[i]+K[i][i];
                for(int j:c) z+=2*K[i][j];
                c.push_back(i);
            }
        }
        assert(0<z && z<27*S);
        return z;
    };
    for(int n:residues) H[n]=calc(n,true);
    for(int n=11;n<=T;n++) if(H[n%W]) exactH[n]=calc(n,false);
    cout<<"smooth "<<k<<" maximum "<<*max_element(H.begin(),H.end())<<endl;
}
pair<int,int> cap(int p){
    if(special && p==11) return {9,5};
    if(special && p==13) return {2,1};
    if(extended && p<=29) return {5,3};
    if(p<=100) return {5,4};
    if(p<=500) return {4,3};
    if(p<=5000) return {3,2};
    return {5,3};
}
// State includes the full Euler product rounded up, lower residue masses,
// and lower masses at individual small integers. All are in residues of 1/S.
struct State {
    I P=S;
    vector<I> A=vector<I>(W);
    vector<pair<int,I>> B{{1,S}};
    State(){A[1]=S;}
    void add(int p){
        auto [b,h]=cap(p);
        I x=p-1;
        P+=up(Z(P)*b*(3LL*p-1),Z(h)*x*x);
        assert(P<1000*S);
        if(p>T) return;
        vector<I> a(W);
        for(int i:residues) a[i]=A[i]+I(Z(A[i])*b/(h*x));
        int r=1;
        Z pw=1;
        for(int j=1;j<=4;j++){
            r=r*p%W;pw*=p;
            Z m=b*((j+1)*x+1),n=h*x*pw;
            for(int i:residues) a[i*r%W]+=I(Z(A[i])*m/n);
        }
        swap(A,a);
        vector<pair<int,I>> small;
        for(auto [v,y]:B) if(v*p<=T){
            small.emplace_back(v,y+I(Z(y)*b/(h*x)));
            for(int j=1,w=p;I(v)*w*p<=T;j++,w*=p)
                small.emplace_back(v*w,I(Z(y)*b*((j+1)*x+1)/(Z(h)*x*w)));
        }
        swap(B,small);
        assert(accumulate(A.begin(),A.end(),I(0))<=P);
    }
    Z saving(int r,I top) const {
        Z z=0;
        for(int i:residues) z+=Z(A[i])*(top-H[i*r%W]);
        return z;
    }
    I early(int q,I top) const {
        Z z=Z(P)*top,pw=1;
        I r=1;
        for(int j=1;j<=4;j++){
            r=r*q%W;pw*=q;
            Z sub=saving(r,top);
            for(auto [v,y]:B) if(v*pw<=T){
                int n=v*pw;
                assert(exactH[n]>0 && H[n%W]>0);
                sub+=Z(y)*max(I(0),H[n%W]-exactH[n]);
            }
            z-=sub*(q-1)/pw;
        }
        return up(z,S);
    }
    I uniform(I top) const {
        Z z=Z(P)*top;
        for(int r:residues) z=min(z,Z(P)*top-saving(r,top));
        return up(z,S);
    }
};
I price(I w,int q) {
    auto [b,h]=cap(q);
    return up(Z(w)*b*b,4*Z(h)*(b-h)*(q-1)*(q-1));
}
I check(int start,int a=0,int b=0){
    State st;
    I top=*max_element(H.begin(),H.end()), initial=0, later=0;
    for(int p:primes) if((p==a || p==b || p>=start) && p<=T){
        initial+=price(st.early(p,top),p);
        st.add(p);
    }
    I w=st.uniform(top);
    I fixed=w;
    for(int p:primes) if(p>T){
        later+=price(w,p);
        auto [b,h]=cap(p);
        w+=up(Z(w)*b*(3LL*p-1),Z(h)*(p-1)*(p-1));
        assert(w<50000*S);
    }
    I rest=up(Z(27)*w,20*(N-30030));
    if (extended) cout<<a<<" "<<b<<" ";
    cout<<start<<" "<<initial<<" "<<fixed<<" "<<later<<" "<<rest
        <<" "<<initial+later+rest<<" / "<<S<<endl;
    return initial+later+rest;
}
// Product estimate with no residue deductions, from first through infinity.
I suffix(int first) {
    I z=0,w=S;
    for(int p:primes) if(p>=first) {
        z+=price(w,p);
        auto [b,h]=cap(p);
        w+=up(Z(w)*b*(3LL*p-1),Z(h)*(p-1)*(p-1));
        assert(w<10000*S);
    }
    return z+up(Z(27)*w,20*(N-30030));
}

// Savings on the diagonal v=w=1, j=k=1, after scaling the loss by (12/125)/U.
I discount(int q){
    auto [b,h]=cap(q);
    I credit=0;
    for(int d=1;d<=5;d++) if(keep(2*d*q+1))
        for(int e=1;e<=5;e++) if(keep(2*e*q+1)) {
            int m=2*lcm(d,e);
            if(12*m<125)
                credit+=I(Z(S)*b*b*(125-12*m)/(Z(125)*m*4*h*(b-h)*q*q));
        }
    return credit;
}

void ranks(){
    I limit=12*S/125;
    I top=*max_element(H.begin(),H.end());
    I late=suffix(277),two=0,three=0;
    int pairs=0;
    for(int p:primes) if(11<=p && p<=29){
        two=max(two,check(71,p)-discount(p));
        State st;
        I a=price(st.early(p,top),p);
        st.add(p);
        for(int q:primes) {
            if(q>67) break;
            if(q<=p || (p==11 && (q==13 || q==17))) continue;
            State t=st;
            I b=price(t.early(q,top),q);
            t.add(q);
            I bound=a+b+up(Z(up(Z(top)*t.P,S))*late,S)-discount(p)-discount(q);
            three=max(three,bound);
            pairs++;
        }
    }
    cout<<"ordinary "<<pairs<<" "<<late<<" "<<two<<" "<<three<<endl;
    assert(pairs==67 && two<limit && three<limit);
    for(int p:{17,13}) {
        special=(p==13);
        I bound=check(277,11,p)-discount(11)-discount(p);
        cout<<"adjusted "<<p<<" "<<discount(11)<<" "<<discount(p)<<" "<<bound<<endl;
        assert(bound<limit);
    }
}

int main(int argc,char** argv){
    if(argc==2 && string(argv[1])=="ranks") extended=true;
    else assert(argc==1);
    sieve();
    diagonal();
    if(extended) {
        ranks();
        return 0;
    }
    for(int p:{29,31,71,101}) {
        I z=check(p);
        if(p==31) {
            assert(z==9325233976591LL);
            assert(Z(125)*z<Z(12)*S);
        }
        if(p==71) {
            assert(z==3141300706868LL);
            assert(Z(10000000)*z<Z(334745)*S);
        }
        if(p==101) {
            assert(z==1976493784708LL);
            assert(Z(50)*z<S);
        }
    }
}
