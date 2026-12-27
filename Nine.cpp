// Exact early losses for up to eight selected primes. See NINE.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <string>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using I = int64_t;
using Z = __int128_t;
constexpr I S = 1000000000000000LL;
constexpr int A = 7, B = 4, N = 20000000;
#ifdef EP273_TEN
constexpr int Q = 179;
#else
constexpr int Q = 127;
#endif
vector<int> primes;
I up(Z u, Z v) {
    assert(u >= 0 && v > 0);
    Z w = (u+v-1)/v;
    assert(w < 800*S);
    return I(w);
}
void sieve() {
    vector<bool> ok(N+1,true);
    for(int p=2;p<=N;p++) if(ok[p]) {
        primes.push_back(p);
        if(p<=N/p) for(int n=p*p;n<=N;n+=p) ok[n]=false;
    }
}
bool reject(I m) {
    for(int p:primes) {
        if(p>1000 || p*p>m) return false;
        if(m%p==0) return true;
    }
    return false;
}
// In bands mode match the exact cap schedule in Count.cpp.
int rate(int p) {
    return p<=7?20:p<=13?36:p<=19?34:p==23?37:40;
}
struct Cell {
    I atom, tail;
    int n, divisors;
    bool known;
};
struct State {
    bool bands;
    vector<Cell> v{{S/2,S/2,1,1,true}};
    vector<pair<int,int>> edges;
    I first=S/2;
    void add(int p,int y,bool known) {
        int m=int(v.size()), a=bands?rate(p):(p<=7?1:A), b=bands?20:(p<=7?1:B);
        first=up(Z(first)*(b*(p-1)+a),b*(p-1));
        for(int j=0;j<m;j++) {
            Cell z=v[j];
            I t=z.tail,w=z.atom;
            v[j].atom=I(Z(w)*(b*p-a)/(b*p));
            for(int h=1;z.n<=y/p;h++) {
                z.n*=p;
                t=h==1?t*a/(b*p):t/p;
                w=h==1?I(Z(w)*a*(p-1)/(b*p*p)):w/p;
                v.push_back({w,t,z.n,z.divisors*(h+1),z.known && known});
            }
        }
    }
    State(const vector<int>& prev,int known,int y,bool useBands=false) : bands(useBands) {
        assert(prev.size()<=8 && known<=int(prev.size()));
        assert(y<=1800000000);
        vector<int> axes{2,3,5,7};
        axes.insert(axes.end(),prev.begin(),prev.end());
        for(int i=0;i<int(axes.size());i++) add(axes[i],y,i<4+known);
        unordered_map<int,int> index;
        for(int i=0;i<int(v.size());i++) {
            bool inserted=index.emplace(v[i].n,i).second;
            assert(inserted);
            assert(1<=v[i].divisors && v[i].divisors<=v[i].n);
        }
        for(int p:axes) for(int i=0;i<int(v.size());i++) if(v[i].n%p==0) {
            int j=index.at(v[i].n/p);
            assert(j<i);
            edges.emplace_back(i,j);
        }
    }
    I loss(int q) const {
        assert(11<=q && q<=Q);
        I den=I(q)*q*q, x=q-1;
        I num=bands?rate(q):A, div=bands?20:B;
        vector<I> off(v.size());
        Z saved=0, clipped=0;
        // Remove only labels with a divisor witnessing compositeness.
        for(int i=0;i<int(v.size());i++) if(q<Q && v[i].known) {
            for(int r=1,k=q;r<=3;r++,k*=q)
                if(reject(2LL*v[i].n*k+1)) off[i]+=den/k;
            saved+=Z(v[i].tail)*off[i];
        }
        // Divisor sums in each coordinate, in increasing exponent order.
        for(auto [i,j]:edges) off[i]+=off[j];
        for(int i=0;i<int(v.size());i++) {
            I all=den*v[i].divisors;
            assert(off[i]*x<=all);
            clipped+=Z(v[i].atom)*min(num*(all-x*off[i]),(num-div)*den*x);
        }
        I total=up(Z(first)*num,div*x)-I(saved*num/(div*den))-I(clipped/(div*den*x));
        assert(total>=0);
        return total;
    }
};
#ifndef EP273_TEN
array<I,9> worst{};
int cases=0;
void check(int mask,int count,int y) {
    ++cases;
    vector<int> prev;
    I sum=0;
    for(int i=0;i<count;i++) if(mask>>i&1) {
        int q=primes[4+i];
        sum+=State(prev,int(prev.size()),y).loss(q);
        prev.push_back(q);
    }
    int known=int(prev.size());
    worst[known]=max(worst[known],sum);
    vector<int> qs;
    for(int j=4+count;primes[j]<=Q;j++) qs.push_back(primes[j]);
    assert(qs.back()==Q);
    int n=int(qs.size());
    vector<I> dp(n,sum);
    while(prev.size()<8) {
        State st(prev,known,y);
        vector<I> next(n);
        I high=0;
        int start=int(prev.size())-known;
        assert(start<n-1);
        for(int j=start;j<n;j++) {
            high=max(high,dp[j]);
            int target=min(n-1,j+1);
            next[target]=max(next[target],high+st.loss(qs[j]));
        }
        prev.push_back(qs[start]);
        dp.swap(next);
        worst[prev.size()]=max(worst[prev.size()],*max_element(dp.begin(),dp.end()));
    }
}
// Unrestricted second moment at the starting point of the suffix.
I product(int k) {
    I w=105*S/4;
    for(int j=0;j<k;j++) {
        I p=primes[4+j];
        w+=up(Z(w)*A*(3*p-1),B*(p-1)*(p-1));
    }
    return w;
}
I suffix(int cutoff,int k) {
    Z w=product(k);
    I cost=0;
    for(I p:primes) if(p>cutoff) {
        I square=(p-1)*(p-1);
        cost+=up(Z(w)*4,3*square);
        w+=up(Z(w)*4*(3*p-1),3*square);
        assert(w<Z(100000)*S);
    }
    return cost+up(Z(27)*w,20*(N-30030));
}
void bands() {
    // Input is the exact charge log of Count.cpp.
    const I cumulative[]={2197585823846,4181125496690,5503373824690,6370892498086,
        7180733954712,7586412466105,7888352453074,8094509875307};
    const I required[]={12355,11688,10807,9677,8132,6235,4062,1665};
    constexpr I fee=800000000, total=85725735310020;
    vector<int> prev;
    I sum=0,old=0;
    for(int i=0;i<8;i++) {
        int q;
        I excess,subtotal;
        bool ok=bool(cin>>q>>excess>>subtotal);
        assert(ok && q==primes[4+i] && subtotal==cumulative[i] && excess==subtotal-old);
        old=subtotal;
        sum+=State(prev,i,1800000000,true).loss(q);
        I rest=total-subtotal*10;
        I count=up(12*S/125-sum-rest,fee);
        cout<<q<<" "<<sum<<" "<<rest<<" "<<count<<endl;
        assert(count==required[i]);
        prev.push_back(q);
    }
}
int main(int argc,char **argv) {
    sieve();
    if(argc==2 && string(argv[1])=="bands") {
        bands();
        return 0;
    }
    assert(argc==1);
    for(int m=0;m<64;m++) {
        // When 11 through 23 are all used, distinguish the status of 31.
        if((m&31)==31) {
            check(m,7,30000000);
            check(m+64,7,30000000);
        } else check(m,6,10000000);
    }
    assert(cases==66);
    for(int k=0;k<=8;k++) cout<<"early "<<k<<" "<<worst[k]<<" "<<product(k)<<endl;
    const int cutoff[]={0,0,0,700,1200,2000,3000,5000,25000};
    for(int k=3;k<=8;k++) {
        for(int j=0;j<k;j++) assert(worst[j]<=worst[k]);
        I tail=suffix(cutoff[k],k);
        I total=worst[k]+tail;
        cout<<"rank "<<k+1<<" "<<cutoff[k]<<" "<<tail<<" "<<total<<endl;
        assert(total<12*S/125);
    }
}
#endif
