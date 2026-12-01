"""Check the CRT compatibility colouring against exact offset matchings."""

from random import Random


def coordinate_colours(modulus, radius):
    colours = {}
    for residue in range(modulus):
        neighbours = {(residue + delta) % modulus for delta in range(-radius, radius + 1)}
        used = {colours[value] for value in neighbours if value in colours}
        colours[residue] = next(colour for colour in range(2 * radius + 1) if colour not in used)
    return colours


def matching_size(left, right, moduli, offsets):
    matching = {}

    def add(index, visited):
        modulus = moduli[index]
        difference = (left[index] - right[index]) % modulus
        for offset in offsets:
            if offset % modulus != difference or offset in visited:
                continue
            visited.add(offset)
            if offset not in matching or add(matching[offset], visited):
                matching[offset] = index
                return True
        return False

    for index in range(len(moduli)):
        add(index, set())
    return len(matching)


def main():
    rng = Random(208)
    checks = 0
    for radius, moduli in [(4, (9, 25, 49, 121)), (9, (25, 49, 121, 169)), (25, (49, 121, 169, 289))]:
        for include_zero in (False, True):
            offsets = tuple(delta for delta in range(-radius, radius + 1) if include_zero or delta)
            coordinate_maps = [coordinate_colours(q, radius) for q in moduli]
            for required in range(2, len(moduli) + 1):
                selected = len(moduli) - required + 1 + include_zero
                classes = []
                for colour_map in coordinate_maps[:selected]:
                    buckets = {}
                    for residue, colour in colour_map.items():
                        buckets.setdefault(colour, []).append(residue)
                    classes.append(tuple(buckets.values()))
                for _ in range(1000):
                    pair = []
                    for index, modulus in enumerate(moduli):
                        residues = rng.choice(classes[index]) if index < selected else range(modulus)
                        pair.append((rng.choice(residues), rng.choice(residues)))
                    left, right = map(tuple, zip(*pair))
                    assert matching_size(left, right, moduli, offsets) < required
                    checks += 1
    print(f"{checks:,} exact compatibility checks passed")


if __name__ == "__main__":
    main()
