// Near-covering by a bounded subfamily. See COMPACT.md.
#define EP273_COMPACT
#include "First.cpp"

constexpr int D=24;
constexpr int cuts[]={103,173,257,509,997,1999,4999,9901,11657,13999,19997,65521};
array<I,F+1> envelope;

Z ceilDiv(Z x,Z y) {
    assert(x>=0 && y>0);
    return (x+y-1)/y;
}

// Convexity bounds every curve between two successive integer arguments.
I height(I x,I y) {
    int j=int(x/y);
    if(j>=F) return envelope[F];
    return envelope[j]-I(Z(envelope[j]-envelope[j+1])*(x%y)/y);
}

struct Rough {
    array<I,D+1> mass{};
    I mean=S;
    Z square=second,cube=S/2;
    Rough() {
        mass[0]=S;
        for(Z x:{1,2,4,6}) cube+=ceilDiv(cube*(7*x*x+12*x+6),x*x*x);
    }
    void add(I p,I a,I b) {
        // Lower masses by the number of factors with multiplicity.
        I z=0;
        for(I& m:mass) {
            I old=m;
            m=I(Z(old)*(b*p-a)/(b*p))+z;
            z=(z+I(Z(old)*a*(p-1)/(b*p)))/p;
        }
        mean+=up(Z(mean)*a,b*(p-2));
        Z x=p-1;
        square+=up(square*a*(3*p-1),b*x*x);
        cube+=ceilDiv(a*(7*cube+ceilDiv(12*cube+ceilDiv(6*cube,x),x)),b*x);
        assert(cube<Z(S)*10000000000000LL);
    }
    I charge(I q,I a,I b) const {
        Z x=q-1;
        Z t=Z(mean)*envelope[0];
        for(int i=0;i<=D;i++) {
            I k=I(1)<<i;
            I v=height((q-1)*(a-b),a*k);
            t-=Z(mass[i])*k*(envelope[0]-v);
        }
        I f=up(t*a,Z(S)*b*x);
        I h=up(square*a*a,4*b*(a-b)*x*x);
        Z j=ceilDiv(4*cube*a*a*a,27*b*(a-b)*(a-b)*x*x*x);
        return I(min(Z(min(f,h)),j));
    }
};

I primesAbove(int y) {
    I maxMean=upper(0),mean=S,early=0,late=0;
    Rough state;
    Table table{{{1,1},S}};
    for(I q:primes) if(q>7) {
        auto [a,b]=q<=y ? pair<I,I>{1,1} :
            q<=STOP ? cap(int(q)) : q<=100000 ? pair<I,I>{3,2} : pair<I,I>{5,4};
        if(q<=STOP) {
            if(q>y) {
                Z z=Z(mean)*maxMean;
                for(auto [key,w]:table) {
                    auto [k,v]=key;
                    int u=int((q-1)*(a-b)*U/(a*k));
                    I hi=upper(u);
                    z-=Z(w)*(maxMean-hi);
                    if(v) for(I m=v*q,pw=q;m<=T;m*=q,pw*=q) {
                        I lo=min(hi,exact.at(int(m)).get(u));
                        z-=Z(w)*(q-1)*(hi-lo)/pw;
                    }
                }
                early+=up(z*a,Z(S)*b*(q-1));
            }
            table=advanceTable(table,q,a,b);
            mean+=up(Z(mean)*a,b*(q-1));
        } else if(q>y) late+=state.charge(q,a,b);
        state.add(q,a,b);
    }
    Z x=LAST-30030;
    I tail=up(5*state.cube,x*x);
    cout<<"primes "<<y<<" "<<early<<" "<<late<<" "<<tail<<" "<<early+late+tail<<endl;
    return early+late+tail;
}

// Geometric reciprocal sums by residue and rounded binary logarithm.
constexpr int G=32,M=96,R=105;
constexpr Z P=Z(1)<<84;
using Row=array<Z,R>;
vector<Row> small(M*G+1);
Row allMass{};
Z total=P/2;

void includePrime(int p) {
    assert(2<=p && p<65536);
    // Maintain p^e <= 2^h * z / unit for e = 1,2,...,32.
    constexpr Z unit=Z(1)<<60;
    int h=0;
    while((1<<h)<p) ++h;
    Z z=p*unit/(1<<h);
    for(int e=1;e<G;e*=2) {
        h*=2;
        z=ceilDiv(z*z,unit);
        if(2*z<=unit) {z*=2; --h;}
    }
    assert(z<=unit);
    Row extra{};
    for(int r=0;r<R;r++) {
        int j=r;
        for(Z z=allMass[r]/p;z>0;z/=p) {
            j=j*p%R;
            extra[j]+=z;
        }
    }
    for(int r=0;r<R;r++) allMass[r]+=extra[r];
    for(int i=h;i<=M*G;i++)
        for(int r=0;r<R;r++) if(small[i-h][r])
            small[i][r*p%R]+=small[i-h][r]/p;
    total=ceilDiv(total*p,p-1);
    assert(total<=P*15);
}

void report(int y,I cost) {
    Z loss=total;
    for(int r=0;r<R;r++) if(gcd(r+1,R)!=1) loss-=allMass[r];
    for(int i=0;i<=G*M;i++) {
        for(int r=0;r<R;r++) if(gcd(r+1,R)==1) loss-=small[i][r];
        assert(loss>=0);
        if(i%G==0 && i/G>=20) {
            I wide=up(loss,P/S);
            cout<<"size "<<y<<" "<<i/G<<" "<<wide<<" "<<cost+wide<<"\n";
        }
    }
    cout.flush();
}

int main() {
    init();
    prepare(true);
    for(int j=0;j<=F;j++) {
        envelope[j]=upper(j*U);
        if(j) assert(envelope[j]<=envelope[j-1]);
    }
    small[G][2]=allMass[2]=total;
    auto it=primes.begin();
    for(int y:cuts) {
        while(*it<=y) includePrime(*it++);
        report(y,primesAbove(y));
    }
}
