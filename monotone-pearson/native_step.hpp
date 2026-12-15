#pragma once
// Integer step signals. All interval endpoints in this file are zero-based.
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <vector>

namespace steps {
using I = std::int64_t;
using U = std::uint64_t;
using Z = __int128;
using Wide = unsigned __int128;
using Runs = std::vector<std::pair<I,I>>;  // length, level
using Ranges = std::vector<std::pair<I,I>>;
constexpr I max_length = I(1)<<36;
constexpr std::size_t max_pairs = 1u<<20;

struct Product {
    Wide hi,lo;
    friend bool operator<(Product a,Product b) {
        return a.hi!=b.hi ? a.hi<b.hi : a.lo<b.lo;
    }
    friend Product operator+(Product a,Product b) {
        Wide sum=a.lo+b.lo;
        return {a.hi+b.hi+(sum<a.lo),sum};
    }
};
inline Product product(Wide a,Wide b) {
    if (((a|b)>>64)==0) return {0,a*b};
    // The cross term occupies at most 115 bits on the validated domain.
    Wide mid=(a>>64)*U(b)+(b>>64)*U(a);
    Wide low=Wide(U(a))*U(b);
    Wide sum=low+(mid<<64);
    return {(a>>64)*(b>>64)+(mid>>64)+(sum<low),sum};
}

struct Score {
    Product lhs,rhs;
    bool passes(bool negative) const {
        return negative ? !(lhs<rhs) : rhs<lhs;
    }
    friend bool operator<(Score a,Score b) {
        return a.lhs+b.rhs < b.lhs+a.rhs;
    }
};
struct Moment {
    I dot=0,sum=0,square=0;
    Moment add(I len,Moment slope) const {
        return {dot+len*slope.dot,sum+len*slope.sum,square+len*slope.square};
    }
};
struct Event {
    I lag;
    Moment diff;
};

inline I validate(const Runs& r) {
    if (r.empty() || r.size()>max_pairs) throw std::invalid_argument("unsupported run count");
    I n=0;
    for (auto [length,x]:r) {
        if (length<=0 || length>max_length-n || x< -1024 || x>1024)
            throw std::invalid_argument("unsupported run length or level");
        n+=length;
    }
    return n;
}
inline void emit(Ranges& out,I a,I b) {
    if (a>b) return;
    if (out.empty() || out.back().second+1<a) out.emplace_back(a,b);
    else out.back().second=std::max(out.back().second,b);
}

struct Template {
    I w=0, sum=0, square=0, p,q;
    Z y;
    bool negative;
    Template(const Runs& pattern,I num,I den):p(num),q(den),negative(num<0) {
        if (den<=0 || den>1000000 || num< -den || num>den)
            throw std::invalid_argument("unsupported threshold");
        if (negative) p= -p;
        w=validate(pattern);
        for (auto [len,x]:pattern) { sum+=len*x; square+=len*x*x; }
        y=Z(w)*square-Z(sum)*sum;
    }
    Score score(Moment m) const {
        Z c=Z(w)*m.dot-Z(sum)*m.sum;
        Z x=Z(w)*m.square-Z(m.sum)*m.sum;
        Wide a=q*std::max(Z(0),negative ? -c : c);
        return {product(a,a),product(p*x,p*y)};
    }
    // With the small-domain guard, the centered moments and scaled
    // operands fit in signed 64 bits. Products fit in signed 128 bits.
    bool fast(Moment m) const {
        I c=w*m.dot-sum*m.sum;
        if (negative ? c>0 : c<=0) return false;
        I x=w*m.square-m.sum*m.sum;
        I a=c*q;
        Z l=Z(a)*a,r=Z(p*x)*(p*I(y));
        return negative ? l>=r : l>r;
    }
    // The clipped quadratic is convex. Each cell has at most two
    // outer passing intervals. For negative thresholds these are misses.
    void cell(Ranges& out,I at,I extent,Moment m,Moment slope) const {
        auto value=[&](I j){ return score(m.add(j,slope)); };
        auto test=[&](I j){ return value(j).passes(negative); };
        bool first=test(0),last=test(extent);
        if (!extent) { if (first) emit(out,at,at); return; }
        if (!first && !last) return;
        I low=0,high=extent;
        if (first && last) {
            // Find the leftmost minimum by comparing successive scores.
            while (low<high) {
                I mid=(low+high)/2;
                if (value(mid+1)<value(mid)) low=mid+1;
                else high=mid;
            }
            if (test(low)) { emit(out,at,at+extent); return; }
        }
        if (first) {
            I l=0,r=high;
            while (l+1<r) {
                I mid=(l+r)/2;
                if (test(mid)) l=mid;
                else r=mid;
            }
            emit(out,at,at+l);
        }
        if (last) {
            I l=low,r=extent;
            while (l+1<r) {
                I mid=(l+r)/2;
                if (test(mid)) r=mid;
                else l=mid;
            }
            emit(out,at+r,at+extent);
        }
    }
};

// Zero extension. A change at text index i and template index j
// adds minus their jump product to the slope at i-j.
inline Ranges sorted(const Runs& x,const Runs& pattern,I num,I den) {
    Template y(pattern,num,den);
    I n=validate(x)-y.w;
    if (n<0 || x.size()+1>max_pairs/(pattern.size()+1))
        throw std::invalid_argument("unsupported shape");
    if (!y.y || num==den) return {};
    std::vector<Event> events;
    events.reserve(std::min<std::size_t>((x.size()+1)*(pattern.size()+3),65536));
    Z dot0=0,sum0=0,sq0=0;
    Moment slope;
    auto record=[&](I lag,Moment v) {
        if (lag<=0) {
            dot0-=Z(lag)*v.dot; sum0-=Z(lag)*v.sum; sq0-=Z(lag)*v.square;
            slope=slope.add(1,v);
        } else if (lag<n) events.push_back({lag,v});
    };
    Runs jumps;
    jumps.reserve(pattern.size()+1);
    I b=0,prev=0;
    for (auto [len,v]:pattern) {
        if (v!=prev) jumps.emplace_back(b,v-prev);
        prev=v; b+=len;
    }
    if (prev) jumps.emplace_back(b,-prev);
    I a=0;
    prev=0;
    auto edge=[&](I v) {
        I d=v-prev, f=v*v-prev*prev;
        if (d) {
            record(a-y.w,{0,d,f}); record(a,{0,-d,-f});
            for (auto [j,dy]:jumps) record(a-j,{-d*dy,0,0});
        }
        prev=v;
    };
    for (auto [len,v]:x) { edge(v); a+=len; }
    edge(0);
    std::sort(events.begin(),events.end(),[](const Event& x,const Event& y){return x.lag<y.lag;});
    Moment m{I(dot0),I(sum0),I(sq0)};
    Ranges out;
    I start=0;
    for (std::size_t i=0;i<events.size();) {
        I stop=events[i].lag;
        y.cell(out,start,stop-start-1,m,slope);
        m=m.add(stop-start,slope); start=stop;
        do { slope=slope.add(1,events[i++].diff); }
        while (i<events.size() && events[i].lag==stop);
    }
    y.cell(out,start,n-start,m,slope);
    if (!y.negative) return out;
    Ranges hits;
    I next=0;
    for (auto [l,r]:out) { emit(hits,next,l-1); next=r+1; }
    emit(hits,next,n);
    return hits;
}
// A second implementation groups equal lags before evaluating cells.
// Each column follows an increasing list of text jumps. At most one
// column per template jump plus its two boundaries is needed.
struct Column {
    I b,weight,side;
    std::size_t cursor;
};
struct Change {
    I at,d,square;
};
inline Ranges tiled(const Runs& x,const Runs& pattern,const Template& y,I n) {
    constexpr I tile=1024;
    std::vector<Change> changes;
    changes.reserve(x.size());
    I a=0,prev=0,B=0;
    for (auto [len,v]:x) {
        B=std::max(B,v<0?-v:v);
        if (prev!=v) changes.push_back({a,v-prev,v*v-prev*prev});
        prev=v; a+=len;
    }
    std::vector<Column> columns;
    columns.reserve(pattern.size()+1);
    I pos=0,u=0,area=0,sq=0;
    std::size_t cur=0;
    Moment m, slope;
    auto column=[&](I b,I weight,I side) {
        if (!weight && !side) return;
        while (cur<changes.size() && changes[cur].at<=b) {
            auto c=changes[cur++];
            area+=(c.at-pos)*u; sq+=(c.at-pos)*u*u;
            pos=c.at; u+=c.d;
        }
        area+=(b-pos)*u; sq+=(b-pos)*u*u; pos=b;
        // Integrate against the template before moving to the next jump.
        if (side>0) { m.sum=area; m.square=sq; }
        slope.dot+=weight*u;
        slope.sum+=side*u; slope.square+=side*u*u;
        if (cur<changes.size() && changes[cur].at-b<n)
            columns.push_back({b,weight,side,cur});
    };
    I b=0, level=0, mark=0;
    for (auto [len,v]:pattern) {
        B=std::max(B,v<0?-v:v);
        if (level!=v || !b) {
            column(b,level-v,b==0?-1:0);
            m.dot+=(area-mark)*level; mark=area;
        }
        level=v; b+=len;
    }
    column(b,level,1);
    m.dot+=(area-mark)*level;

    Ranges out;
    I start=0;
    bool narrow=Z(y.w)*y.w*B*B*std::max(I(2),y.q)<(Z(1)<<63);
    bool passed=narrow && y.fast(m);
    auto advance=[&](I stop,Moment jump) {
        if (!(jump.dot|jump.sum|jump.square)) return;
        Moment end=m.add(stop-start,slope);
        if (narrow) {
            bool last=y.fast(end);
            // With two failing endpoints convexity rules out the whole
            // cell. The remaining cells share one endpoint with the next.
            if (passed || last) {
                if (stop==start+1) emit(out,start+(!passed),stop-(!last));
                else y.cell(out,start,stop-start,m,slope);
            }
            passed=last;
        } else y.cell(out,start,stop-start-1,m,slope);
        m=end; start=stop;
        slope=slope.add(1,jump);
    };
    // On dense lags it is cheaper to integrate a direct histogram.
    // Two additional cursors handle the window endpoints.
    if (narrow && n<=(1<<20) && n<=I((x.size()+1)*(pattern.size()+1))*3) {
        std::vector<I> at(n+1);
        std::size_t left=changes.size(),right=changes.size();
        for (auto c:columns) {
            if (c.side<0) left=c.cursor;
            if (c.side>0) right=c.cursor;
            if (!c.weight) continue;
            for (std::size_t i=c.cursor;i<changes.size();++i) {
                auto j=changes[i];
                if (j.at-c.b>=n) break;
                at[j.at-c.b]+=c.weight*j.d;
            }
        }
        I begin=-1;
        for (I i=0;i<=n;++i) {
            if (y.fast(m)) {
                if (begin<0) begin=i;
            } else if (begin>=0) {
                out.emplace_back(begin,i-1); begin=-1;
            }
            if (i==n) break;
            slope.dot+=at[i];
            if (left<changes.size() && changes[left].at==i) {
                slope.sum-=changes[left].d; slope.square-=changes[left++].square;
            }
            if (right<changes.size() && changes[right].at-y.w==i) {
                slope.sum+=changes[right].d; slope.square+=changes[right++].square;
            }
            m=m.add(1,slope);
        }
        if (begin>=0) out.emplace_back(begin,n);
    } else {
        // Bits are set exactly when their moment entry has been initialized.
        Moment changesAt[tile];
        I next=n;
        for (auto c:columns) next=std::min(next,changes[c.cursor].at-c.b);
        while (next<n) {
            I lo=next,hi=std::min(n,lo+tile);
            U active[tile/64]={};
            next=n;
            for (auto& c:columns) {
                while (c.cursor<changes.size()) {
                    const auto& j=changes[c.cursor];
                    I lag=j.at-c.b;
                    if (lag>=hi) { next=std::min(next,lag); break; }
                    ++c.cursor;
                    I k=lag-lo;
                    U bit=U(1)<<(k%64);
                    auto& bits=active[k/64];
                    auto& v=changesAt[k];
                    if (!(bits&bit)) { v={}; bits|=bit; }
                    v.dot+=c.weight*j.d;
                    v.sum+=c.side*j.d;
                    v.square+=c.side*j.square;
                }
            }
            for (I i=0;i<tile/64;++i) {
                for (U bits=active[i];bits;bits&=bits-1) {
                    I k=64*i+__builtin_ctzll(bits);
                    advance(lo+k,changesAt[k]);
                }
            }
        }
        y.cell(out,start,n-start,m,slope);
    }
    if (!y.negative) return out;
    Ranges hits;
    I cursor=0;
    for (auto [l,r]:out) { emit(hits,cursor,l-1); cursor=r+1; }
    emit(hits,cursor,n);
    return hits;
}
inline Ranges query(const Runs& x,const Runs& pattern,I num,I den) {
    Template y(pattern,num,den);
    I n=validate(x)-y.w;
    if (n<0 || x.size()+1>max_pairs/(pattern.size()+1))
        throw std::invalid_argument("unsupported shape");
    if (!y.y || num==den) return {};
    if (n>4096*I(x.size()+1)) return sorted(x,pattern,num,den);
    return tiled(x,pattern,y,n);
}
} // namespace steps
