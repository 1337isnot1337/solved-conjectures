
# One pair-only witness and four witnesses using a single tripod.
# Each tuple lists cuts, word, fixed pairs, tripod leaves and the auxiliary node,
# then the six-path lists (center bit 0 first, 1 second).
CASES = (
    (((0, 3), (8, 9)), "0101111101000", "ae bc fh jm", "",
     ("ab ae agmj bcidj bhfle ekj",)),
    (((0, 3), (9, 7)), "0110011011100", "bd fh jl", "aeim",
     ("hbaz hci hfl idjl iz lkez", "ab agmflke az bdje bhciz ez")),
    (((0, 5),), "011101100110", "ac ef ij", "dhkl",
     ("abhz acid aglfk djek dz kz", "fej fkz flgabh hcij hz jdz")),
    (((0, 5),), "011100100110", "be gh kl", "afji",
     ("hbaz hcidj hgl jekl jz lfz", "ab aglf az bekf bhcidjz fz")),
    (((0, 5), (10, 7)), "0111001001110", "ak ce gh", "bfji",
     ("ab agmlfz akej bhcidj bz jz", "cekf chg cidjz flmg fz gabz")),
)
REFLECTED = (((0, 5), (9, 9)), "0111011001100")
LAST = (((0, 3),), "010111110000")


def check_cases(found):
    assert found == {REFLECTED, LAST} | {(s, w) for s, w, *_ in CASES}
    sites, word = REFLECTED
    _, groups = network(sites)
    new_sites = tuple(sorted(((9-i) % 11, 12-k) for i, k in sites))
    new_word = "".join(word[j] for i in range(11) for j in reversed(groups[(9-i) % 11]))
    assert (new_sites, new_word) == CASES[1][:2]
    for sites, word, fixed, tripod, lists in CASES:
        arcs, groups = network(sites)
        pairs = fixed.split()
        links = [""]
        if tripod:
            a, b, c, d = sorted(tripod)
            links = [a+c, b+d]
        for arc in links:
            matching = pairs + ([arc] if arc else [])
            assert linked(arcs, [(ABC.index(x), ABC.index(y)) for x, y in matching])
        disk = pairs + [v+"z" for v in tripod[:3]]
        colors = dict(zip(ABC, map(int, word)))
        assert len(lists) == len(links)
        for b, walks in enumerate(lists):
            colors["z"] = b
            ends = {end for walk in walks.split() for end in (walk[0], walk[-1])}
            paths(rim_order(groups), disk, {u: colors[u] for u in ends}, walks)
    _, groups = network(LAST[0])
    w = LAST[1]
    odd = {(2*i-1) % 11 for i in range(11) if w[groups[i][0]] == w[groups[(i+5) % 11][-1]]}
    assert odd == {0, 2}
    print("Seven words. Six ruled out by paths. Last crossing indices:", sorted(odd))


if __name__ == "__main__":
    check_tests()
    check_cases(set(words()))
