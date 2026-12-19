// Exact cover with integer demands and binary choices.
#pragma once
#include <array>
#include <cstddef>
#include <vector>

template<int Rows, int Width, int PriorityStart = 0>
struct ContactCover {
    struct Option {
        int size;
        int rows[Width];
    };
    std::array<int, Rows> need;
    std::vector<Option> options;
    std::vector<int> members[Rows];

    void add(const Option& opt) {
        for (int k = 0; k < opt.size; ++k)
            members[opt.rows[k]].push_back(options.size());
        options.push_back(opt);
    }

    std::array<int, Rows> left{};
    std::vector<int> state, trail;
    // A chosen option has sign +1, a rejected one -1. Equal remaining
    // supply and demand force every remaining option, zero demand none.
    bool set(int j, int sign) {
        if (state[j]) return state[j] == sign;
        state[j] = sign;
        trail.push_back(j);
        const Option& opt = options[j];
        for (int k = 0; k < opt.size; ++k) {
            int r = opt.rows[k];
            --left[r];
            if (sign == 1) --need[r];
        }
        for (int k = 0; k < opt.size; ++k) {
            int r = opt.rows[k];
            if (need[r] < 0 || left[r] < need[r]) return false;
            if (left[r] && (need[r] == 0 || left[r] == need[r])) {
                int force = need[r] ? 1 : -1;
                for (int h : members[r])
                    if (!state[h] && !set(h, force)) return false;
            }
        }
        return true;
    }
    void undo(std::size_t n) {
        while (trail.size() > n) {
            int j = trail.back();
            trail.pop_back();
            const Option& opt = options[j];
            for (int k = 0; k < opt.size; ++k) {
                int r = opt.rows[k];
                ++left[r];
                if (state[j] == 1) ++need[r];
            }
            state[j] = 0;
        }
    }
    bool search() {
        int best = 100000, target = -1;
        for (int i = 0; i < Rows; ++i) if (need[i]) {
            int n = left[i];
            if (n < need[i]) return false;
            int cost = need[i] == 1 ? n : n*(n-1)/2;
            // Branch order only. Prefer equations with small supply.
            if (i < PriorityStart) cost *= 3;
            if (cost < best) { best = cost; target = i; }
        }
        if (target == -1) return true;
        // Partition by the first chosen member. Forbidding one can
        // force others, including the last member needed at target.
        auto start = trail.size();
        for (int j : members[target]) if (!state[j]) {
            auto before = trail.size();
            if (set(j, 1) && search()) return true;
            undo(before);
            if (!set(j, -1)) break;
            if (!need[target]) {
                if (search()) return true;
                break;
            }
        }
        undo(start);
        return false;
    }
    bool run() {
        state.resize(options.size());
        for (int i = 0; i < Rows; ++i) left[i] = members[i].size();
        for (int i = 0; i < Rows; ++i) {
            if (left[i] < need[i]) return false;
            if (left[i] && (need[i] == 0 || left[i] == need[i])) {
                int force = need[i] ? 1 : -1;
                for (int j : members[i])
                    if (!state[j] && !set(j, force)) return false;
            }
        }
        return search();
    }
};
