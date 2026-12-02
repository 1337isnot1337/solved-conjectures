#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
using Bits = __uint128_t;
int low(Bits x) {
  uint64_t lo = x;
  return lo ? std::countr_zero(lo) : 64 + std::countr_zero(uint64_t(x >> 64));
}
int pop(Bits x) {
  return std::popcount(uint64_t(x)) + std::popcount(uint64_t(x >> 64));
}
Bits bit(int j) { return Bits(1) << j; }
int base;
Bits full;
Bits conflicts[128][128];
std::map<int, std::pair<uint64_t, Bits>> cards;
unsigned long long nodes;
void extend(Bits used, Bits live, Bits covered) {
  ++nodes;
  if (covered == full) {
    std::cout << "mask " << base << " " << uint64_t(used >> 64) << " "
              << uint64_t(used) << "\n";
    auto &c = cards[pop(used)];
    ++c.first;
    c.second = used;
    return;
  }
  int l = pop(live), k = pop(used);
  if (k * l + l * (l + 1) / 2 < pop(full ^ covered))
    return;
  Bits reachable = covered;
  for (Bits q = live; q && reachable != full; q &= q - 1) {
    int y = low(q);
    reachable |= bit(y);
    for (Bits a = (used | live) & (bit(y) - 1); a && reachable != full;
         a &= a - 1)
      reachable |= bit((2 * y - low(a)) % base);
  }
  if (reachable != full)
    return;
  while (live) {
    int d = low(live);
    Bits digit = bit(d);
    live ^= digit;
    Bits remaining = live, next = covered | digit;
    if (base % 2 == 0)
      remaining &= ~bit((d + base / 2) % base);
    for (Bits a = used; a; a &= a - 1) {
      int x = low(a);
      remaining &= ~conflicts[x][d];
      next |= bit((2 * d - x) % base);
    }
    extend(used | digit, remaining, next);
  }
}
int main(int argc, char **argv) {
  for (int i = 1; i < argc; ++i) {
    base = atoi(argv[i]);
    if (base < 2 || base > 127)
      return 1;
    full = bit(base) - 1;
    cards.clear();
    nodes = 0;
    for (int x = 0; x < base; ++x)
      for (int y = 0; y < base; ++y) {
        auto &c = conflicts[x][y];
        c = bit((2 * x - y + base) % base) | bit((2 * y - x + base) % base);
        for (int z = 0; z < base; ++z)
          if ((2 * z - x - y) % base == 0)
            c |= bit(z);
      }
    Bits initial = full ^ 1;
    if (base % 2 == 0)
      initial &= ~bit(base / 2);
    extend(1, initial, 1);
    std::cout << base << " nodes " << nodes << " sizes";
    for (auto [s, v] : cards)
      std::cout << " " << s << ":" << v.first << ":" << uint64_t(v.second >> 64)
                << "," << uint64_t(v.second);
    std::cout << std::endl;
  }
}
