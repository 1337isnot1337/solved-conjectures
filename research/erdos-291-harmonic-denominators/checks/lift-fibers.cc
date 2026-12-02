#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char** argv) {
    const int limit = argc > 1 ? std::atoi(argv[1]) : 10000;
    std::vector<bool> composite(limit+1);
    std::puts("p,roots,collision_pairs,lift_max,children,peak_fiber,actual_weight,terminal_weight,collision_weight");
    for (int p=3; p<=limit; p+=2) {
        if (composite[p]) continue;
        for (int64_t j=int64_t(p)*p; j<=limit; j+=2*p) composite[j]=true;
        const int64_t modulus=int64_t(p)*p;
        std::vector<int> inverse(p), harmonic(p), frequency(p), lift_frequency(p), digits;
        frequency[0]=1;
        inverse[1]=1;
        int64_t total=0;
        std::vector<int> targets;
        for (int i=1; i<p; ++i) {
            if (i>1) inverse[i]=p-int64_t(p/i)*inverse[p%i]%p;
            const int64_t inv=inverse[i];
            const int64_t carry=(i*inv-1)/p;
            const int64_t correction=(p-(carry*inv)%p)%p;
            total=(total+inv+int64_t(p)*correction)%modulus;
            harmonic[i]=total%p;
            ++frequency[harmonic[i]];
            if (!harmonic[i]) {
                digits.push_back(i);
                const int target=(p-total/p)%p;
                targets.push_back(target);
                ++lift_frequency[target];
            }
        }
        int collisions=0, children=0, lift_max=0;
        for(int f:lift_frequency) { collisions+=f*(f-1)/2; lift_max=std::max(lift_max,f); }
        double actual=0, terminal=0, overlaps=0;
        for (size_t k=0;k<digits.size();++k) {
            const int d=digits[k], target=targets[k];
            children+=frequency[target];
            double val=0;
            for(int j=0;j<p;++j) if(harmonic[j]==target)
                val+=std::log1p(1.0/(int64_t(d)*p+j))/std::log(p);
            actual+=val;
            if(d==p-1) terminal+=val;
            if(lift_frequency[target]>1) overlaps+=val;
        }
        std::printf("%d,%zu,%d,%d,%d,%d,%.12g,%.12g,%.12g\n",p,digits.size(),collisions,lift_max,children,*std::max_element(frequency.begin(),frequency.end()),actual,terminal,overlaps);
    }
}
