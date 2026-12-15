// Two dense controls use prepared text moments. Only the benchmark and
// small tests allocate storage proportional to the uncompressed length.
#include "native_step.hpp"
#include <chrono>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>

namespace {
using namespace steps;
using Clock = std::chrono::steady_clock;
using Time = Clock::time_point;
double us(Time start) {
    return std::chrono::duration<double,std::micro>(Clock::now()-start).count();
}
struct Prepared {
    std::vector<I> prefix,sums,var;
    Runs edges;
    I w,n;
    Prepared(const Runs& x,I width) : w(width),n(validate(x)-w) {
        I N=n+w;
        if (n<0 || N>(1<<20)) throw std::invalid_argument("dense size");
        prefix.resize(N+1);
        sums.resize(n+1); var.resize(n+1);
        std::vector<I> sq(N+1);
        I k=0,p=0;
        for (auto [len,a]:x) {
            if (p!=a) edges.emplace_back(k,a-p);
            p=a;
            for (I j=0;j<len;++j,++k) {
                prefix[k+1]=prefix[k]+a; sq[k+1]=sq[k]+a*a;
            }
        }
        if (p) edges.emplace_back(N,-p);
        for (I i=0;i<=n;++i) {
            sums[i]=prefix[i+w]-prefix[i];
            var[i]=w*(sq[i+w]-sq[i])-sums[i]*sums[i];
        }
    }
    // Here q*W^2*B^2 is checked to fit in a signed 64-bit integer.
    inline bool hit(const Template& y,I i,I dot) const {
        I c=w*dot-sums[i]*y.sum;
        if (y.negative && c>0) return true;
        if (!y.negative && c<=0) return false;
        I a=c*y.q;
        Z l=Z(a)*a, r=Z(y.p*var[i])*(y.p*I(y.y));
        return y.negative ? l<r : l>r;
    }
    template<bool Histogram>
    Ranges dense(const Runs& pattern,I num,I den) const {
        Template y(pattern,num,den);
        if (y.w!=w) throw std::invalid_argument("width mismatch");
        if (!y.y || num==den) return {};
        Runs dy;
        I k=0,p=0;
        for (auto [len,a]:pattern) {
            if (p!=a) dy.emplace_back(k,p-a);
            p=a; k+=len;
        }
        if (p) dy.emplace_back(k,p);
        I first=-1;
        Ranges out;
        auto accept=[&](I i,I dot) {
            if (hit(y,i,dot)) { if (first<0) first=i; }
            else if (first>=0) { out.emplace_back(first,i-1); first=-1; }
        };
        if constexpr (Histogram) {
            // Deposit the second differences without sorting, then integrate.
            std::vector<I> at(n+1);
            I dot=0,slope=0;
            for (auto [j,v]:dy) {
                dot+=prefix[j]*v;
                for (auto [i,u]:edges) {
                    if (i<=j) slope+=u*v;
                    else if (i-j<n) at[i-j]+=u*v;
                    else break;
                }
            }
            for (I i=0;i<=n;++i) {
                accept(i,dot);
                slope+=at[i]; dot+=slope;
            }
        } else {
            // Block the temporary dot array so each template jump can
            // update a contiguous vector that stays in cache.
            constexpr I block=1024;
            alignas(64) I tmp[block];
            for (I b=0;b<=n;b+=block) {
                I nr=std::min(block,n-b+1);
                std::fill(tmp,tmp+nr,I(0));
                for (auto [j,v]:dy) {
                    const I* row=prefix.data()+j+b;
                    for (I t=0;t<nr;++t) tmp[t]+=v*row[t];
                }
                for (I t=0;t<nr;++t) accept(b+t,tmp[t]);
            }
        }
        if (first>=0) out.emplace_back(first,n);
        return out;
    }
};

void run(std::istream& row,I r,I s,I num,I den,I reps) {
    if (r<1 || s<1 || r>I(max_pairs) || s>I(max_pairs)) throw std::invalid_argument("input size");
    Runs x(r),y(s);
    for (auto* v:{&x,&y})
        for (auto& [n,k]:*v) if (!(row>>n>>k)) throw std::invalid_argument("input record");
    row>>std::ws;
    if (!row.eof() || reps>10000 || reps< -1) throw std::invalid_argument("invalid record");
    auto ref=query(x,y,num,den);
    if (ref!=sorted(x,y,num,den)) throw std::logic_error("sorted disagreement");
    if (reps==0) {
        std::cout<<ref.size();
        for (auto [a,b]:ref) std::cout<<' '<<a<<' '<<b;
        std::cout<<'\n'; return;
    }
    I B=0;
    for (auto* v:{&x,&y}) for (auto e:*v) B=std::max(B,e.second<0?-e.second:e.second);
    I W=validate(y);
    if (Z(den)*W*W*B*B>std::numeric_limits<I>::max()) throw std::invalid_argument("dense products");
    auto start=Clock::now();
    Prepared text(x,W);
    double prep=us(start);
    auto check=[&](const Ranges& result) {
        if (ref!=result) throw std::logic_error("control disagreement");
    };
    check(text.dense<false>(y,num,den));
    check(text.dense<true>(y,num,den));
    if (reps<0) { std::cout<<"OK\n"; return; }
    std::vector<double> timing[4];
    for (I round=0;round<reps;++round) {
        for (int z=0;z<4;++z) {
            int method=int((z+round)%4);
            auto now=Clock::now();
            auto out=method==0 ? query(x,y,num,den) :
                     method==3 ? sorted(x,y,num,den) :
                     method==1 ? text.dense<false>(y,num,den) : text.dense<true>(y,num,den);
            double t=us(now);
            check(out);
            timing[method].push_back(t);
        }
    }
    std::cout<<ref.size()<<','<<prep;
    for (auto& v:timing) {
        std::sort(v.begin(),v.end());
        std::cout<<','<<v[v.size()/2];
    }
    std::cout<<'\n';
}
}
int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string line;
    std::size_t number=0;
    while (std::getline(std::cin,line)) {
        ++number;
        std::istringstream row(line);
        I r,s,p,q,reps;
        try {
            if (!(row>>r>>s>>p>>q>>reps)) throw std::invalid_argument("invalid record");
            run(row,r,s,p,q,reps);
        } catch (const std::invalid_argument&) {
            std::cout<<"unsupported\n";
        } catch (const std::exception& e) {
            std::cerr<<"case "<<number<<": "<<e.what()<<'\n';
            return 1;
        }
    }
    return 0;
}
