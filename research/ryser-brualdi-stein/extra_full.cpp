// Closure search in partial Latin arrays with h+1 rows, h+2 columns, h symbols.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <stdexcept>

using Bits = std::uint32_t;
constexpr int L = 24;
constexpr Bits flag(int x) { return Bits(1) << x; }
constexpr int first(Bits s) { return std::countr_zero(s); }

struct Board {
    int cell[L][L] = {};   // symbol + 1
    Bits row[L] = {}, col[L] = {}, used[L] = {}, required[L] = {};
    Bits rows[L] = {};     // rows where a symbol is known
    int where[L][L] = {}; // column of (symbol, row)

    void set(int r, int c, int s) {
        cell[r][c] = s+1;
        row[r] |= flag(s);
        col[c] |= flag(s);
        used[r] |= flag(c);
        rows[s] |= flag(r);
        where[s][r] = c;
    }
};

struct Search {
    int h;
    Bits symbols, allrows, allcols;
    std::uint64_t cap, nodes = 0, matched = 0;
    int longest = 0;

    Search(int h, std::uint64_t n) :
        h(h), symbols(flag(h)-1), allrows(flag(h+1)-1), allcols(flag(h+2)-1), cap(n) {}

    // Enumerate matches using all remaining symbols, disjoint from our choices.
    bool complete(Board& b, Bits todo, Bits rs, Bits cs) {
        if (!todo) {
            ++matched;
            int r = first(rs);
            b.required[r] |= cs;
            return std::popcount(b.used[r] | b.required[r]) <= h;
        }
        int s = -1, smallest = h+2;
        for (Bits t = todo; t; t &= t-1) {
            int k = first(t);
            int count = std::popcount(b.rows[k] & rs);
            if (count < smallest) {
                s = k;
                smallest = count;
                if (count <= 1) break;
            }
        }
        for (Bits x = b.rows[s] & rs; x; x &= x-1) {
            int r = first(x), c = b.where[s][r];
            if ((cs & flag(c)) &&
                !complete(b,todo ^ flag(s), rs ^ flag(r), cs ^ flag(c))) return false;
        }
        return true;
    }


    unsigned solutions = 0, allowed=0;
    bool extend(const Board& b) {
        if (++nodes > cap) throw std::runtime_error("limit");
        int rr=-1,cc=-1,best=7;
        Bits options=0;
        for(int r=0;r<7;r++)
            for (Bits xs=b.required[r]&~b.used[r];xs;xs&=xs-1){
                int c=first(xs);
                Bits legal = symbols & ~(b.row[r]|b.col[c]);
                if(!legal) return false;
                if(std::popcount(legal)<best){
                    best=std::popcount(legal);
                    rr=r;cc=c;options=legal;
                }
            }
        if(rr<0) return true;
        for(Bits xs=options;xs;xs&=xs-1){
            int s=first(xs); Board next=b;
            next.set(rr,cc,s);
            if(complete(next,symbols^flag(s),allrows^flag(rr),allcols^flag(cc)) && extend(next)) return true;
        }
        return false;
    }
    int row_ex[160], col_ex[160], sym_ex[160], num=0;
    int sizes[50]={}, best=0;
    void all(const Board& b,int pos, int n){
        if(pos==num){
            for(int r=0;r<=h;r++) if(b.required[r]&~b.used[r]) return;
            sizes[n]++;
            best=std::max(best,n);
            return;
        }
        all(b,pos+1,n);
        int r=row_ex[pos], c=col_ex[pos], s=sym_ex[pos];
        if(b.cell[r][c] || ((b.row[r]|b.col[c])&flag(s))) return;
        Board next=b;
        next.set(r,c,s);
        if(complete(next,symbols^flag(s),allrows^flag(r),allcols^flag(c))) all(next,pos+1,n+1);
    }
    void run(const char* word) {
        Board b;
        for(int r=0;r<7;++r) for(int c=0;c<8;++c)
            if(word[8*r+c]!='.') b.set(r,c,word[8*r+c]-'A');
        if(!complete(b,symbols,allrows,allcols)) throw std::runtime_error("bad initial state");
        for(int r=0;r<7;++r) {
            for(int c=0;c<8;++c) if(!b.cell[r][c]){
                for(Bits xs=symbols & ~(b.row[r]|b.col[c]);xs;xs&=xs-1){
                    int s=first(xs);
                    ++allowed;
                    Board next=b; next.set(r,c,s);
                    if(complete(next,symbols^flag(s),allrows^flag(r),allcols^flag(c)) && extend(next)){
                        ++solutions;
                        row_ex[num]=r;col_ex[num]=c;sym_ex[num++]=s;
                        std::printf(" %d%d%c",r,c,'A'+s);
                    }
                }
            }
        }
        int n=0;
        for(int i=0;i<7;i++)n+=std::popcount(b.used[i]);
        all(b,0,n);
        std::printf("\nmaximum=%d\n",best);
        for(int j=n;j<=best;j++)std::printf("%d: %d ",j,sizes[j]);
        std::printf("\n%u of %u additional triples possible after %llu nodes\n",solutions,allowed,(unsigned long long) nodes);
    }
};

int main(){
    const char* pattern[] = {
        "A......BCB..A..D.DC..E...FED.......CE.F.....CFD.F.B...AE",
        "A......BCB..A..E.DC...F...EDF......CED...C...FE.D..B..AF",
        "A.....DBCB..D....ACF..B...FD..CE...CEB....E..F.C.EB...AD"
    };
    for(auto p:pattern){
        Search t(6, 1000000); t.run(p);
    }
}
