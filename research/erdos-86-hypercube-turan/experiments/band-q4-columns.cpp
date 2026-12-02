#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <immintrin.h>
#include <unordered_map>
#include <vector>
#include "band-q4-support.h"

int main() {
    uint32_t faces[4][2]{};
    int edge_lo[12], edge_hi[12];
    int edge_number=0;
    for (int axis=0;axis<4;++axis) for (int x=0;x<16;++x) {
        if ((x>>axis)&1) continue;
        if (axis<3 && x<8) {
            int j=axis*4+__builtin_popcount((~0U<<x)&0);  // computed below in order
            (void)j;
        }
        for (int d=0;d<4;++d) if (d!=axis) faces[d][(x>>d)&1]|=1U<<edge_number;
        ++edge_number;
    }
    int j=0;
    for (int axis=0;axis<3;++axis) for (int x=0;x<8;++x) if (!((x>>axis)&1)) {
        edge_lo[j]=x; edge_hi[j++]=x|(1<<axis);
    }
    int bad[256]{};
    for (int v=0;v<256;++v) for (int i=0;i<12;++i)
        if (((v>>edge_lo[i])&1) && ((v>>edge_hi[i])&1)) bad[v]|=1<<i;
    for (int shift=-2;shift<=1;++shift) {
        std::unordered_map<uint64_t,uint32_t> hist;
        int avail=0;
        for (int x=0;x<8;++x) {
            int level=shift+__builtin_popcount((unsigned)x);
            if (level>=0 && level<3) avail|=1<<x;
        }
        for (int a=0;a<4096;++a) if (classes[shift+2][a]>=0) {
            uint32_t low=_pdep_u32(a,faces[3][0]);
            for (int b=0;b<4096;++b) if (classes[shift+3][b]>=0) {
                uint32_t pair=low|_pdep_u32(b,faces[3][1]);
                for(int v=avail;;v=(v-1)&avail) {
                    if (!(bad[v]&a&b)) {
                        uint32_t mask=pair|((uint32_t)v<<24);
                        int numbers[2][4];
                        bool ok=true;
                        for(int d=0;d<4 && ok;++d) for(int side=0;side<2;++side) {
                            int id=classes[shift+2+side][_pext_u32(mask,faces[d][side])];
                            if(id<0) {ok=false;break;}
                            numbers[side][d]=id;
                        }
                        if(ok) {
                            uint64_t id=0;
                            for(int side=0;side<2;++side) {
                                std::sort(numbers[side],numbers[side]+4);
                                for(int d=0;d<4;++d) id=(id<<8)|numbers[side][d];
                            }
                            hist.emplace(id,mask);
                        }
                    }
                    if(!v)break;
                }
            }
        }
        std::fprintf(stderr,"shift %d columns %zu\n",shift,hist.size());
        for(auto [id,mask]:hist) std::printf("%d %llu %u\n",shift,(unsigned long long)id,mask);
    }
}
