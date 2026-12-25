"""Keep every connected component of proof imports on one hosted runner."""

from graphlib import TopologicalSorter
from pathlib import Path
import sys

from replay_lean import imports_of, project_namespace, replay_plan

# Build plus kernel-replay seconds of the import components that take five
# minutes or more: the mean of two complete runs on 24 December 2026. The key
# is the component's first module in registry order. These numbers only balance
# the groups. A stale or missing entry costs time, never coverage.
COMPONENT_SECONDS = {
    "Conjectures.OravcovaSotakBasic": 10371,
    "Conjectures.OrdinaryDarcaisCharacteristic": 5023,
    "Conjectures.DukesRevstackAlternation": 4388,
    "Conjectures.DukeErdosRodlTenCycles": 3966,
    "Conjectures.BraunBrueggeBicyclicBridgeCounts": 1865,
    "Conjectures.CircularSmallInsertionBlocks": 1662,
    "Conjectures.LassalleBernsteinAtIndex": 1610,
    "Conjectures.FranklFamily": 1579,
    "Conjectures.FerayConjugatePowerWordFibers": 1475,
    "Conjectures.JinNebel.Statement": 1253,
    "Conjectures.ChenKhareSahiOrthogonalityData": 1112,
    "Conjectures.ErdosFaudreeOrdmanCliqueRatio": 1042,
    "Conjectures.ErdosPinnedDistances": 901,
    "Conjectures.MooreRootsBasic": 846,
    "Conjectures.LiBasic": 795,
    "Conjectures.NHLocalIMarkBase": 789,
    "Conjectures.PostageModuli": 694,
    "Conjectures.PomeranceSarkozyFactorialTail": 686,
    "Conjectures.Asides.Xkcd2529Walk": 672,
    "Conjectures.CompoundTraceCore": 665,
    "Conjectures.BukhIndependentDistances.Fourier": 632,
    "Conjectures.GrinshpanCore": 612,
    "Conjectures.Erdos66GraphBasic": 563,
    "Conjectures.AgnosticVC.Exchangeability": 549,
    "Conjectures.RainbowSevenCycleDefs": 549,
    "Conjectures.LonelinessPrimeFilteringFourProfiles": 528,
    "Conjectures.JalanMoshkovitzCore": 511,
    "Conjectures.FPPLimitShape.AhlbergHoffman.Bridge.IsoWalk": 499,
    "Conjectures.HadamardAutomorphismArithmeticBasic": 454,
    "Conjectures.YanPengSparsePerfection.Basic": 447,
    "Conjectures.GrekosTypicalOrder": 437,
    "Conjectures.RectangleEncoding": 423,
    "Conjectures.LiuMubayiNonjump.Certificate": 414,
    "Conjectures.TriangularDnQuadruples.Pell": 368,
    "Conjectures.OddEquationCore": 355,
    "Conjectures.NemethSeberryShuCongruence": 350,
    "Conjectures.AFKKRandomInducedSubgraphs": 346,
    "Conjectures.Erdos611Basic": 315,
    "Conjectures.DensityFolkmanDefs": 307,
    "Conjectures.WachsCompleteGraphCoefficientFormula": 303,
}
# The mean for modules in every other component.
MODULE_SECONDS = 6.6
# One checker process keeps every module file of its group open. Hosted runners
# have replayed 1,732 modules at once, so do not fill a group much beyond that.
GROUP_MODULES = 1800


def seconds(component):
    """Estimate a component's work from measured parts, or from its size."""
    measured = sum(COMPONENT_SECONDS.get(name, 0) for name in component)
    return measured or MODULE_SECONDS * len(component)


def partition(modules, dependencies, count):
    """Assign whole components, retaining the registered order within a group."""
    if not 1 <= count <= len(modules):
        raise ValueError("Invalid prebuild group count")
    if len(set(modules)) != len(modules) or set(modules) != set(dependencies):
        raise ValueError("Prebuild nodes must match the registered modules exactly")
    adjacent = {name: set() for name in modules}
    for name, imports in dependencies.items():
        for dep in imports:
            if dep not in adjacent:
                raise ValueError(f"Unexpected local import in {name}: {dep}")
            adjacent[name].add(dep)
            adjacent[dep].add(name)
    tuple(TopologicalSorter(dependencies).static_order())

    components = []
    seen = set()
    for name in modules:
        if name in seen:
            continue
        component = {name}
        stack = [name]
        while stack:
            for neighbor in adjacent[stack.pop()] - component:
                component.add(neighbor)
                stack.append(neighbor)
        seen.update(component)
        components.append(component)

    # Equal loads break ties in registry order, independent of the hash seed.
    if len(components) < count:
        raise ValueError("Too few independent components for this many runners")
    loads, sizes = [0] * count, [0] * count
    owner = {}
    for component in sorted(components, key=seconds, reverse=True):
        room = [i for i in range(count) if sizes[i] + len(component) <= GROUP_MODULES]
        index = min(room or range(count), key=loads.__getitem__)
        loads[index] += seconds(component)
        sizes[index] += len(component)
        owner.update(dict.fromkeys(component, index))
    groups = [[] for _ in loads]
    for name in modules:
        groups[owner[name]].append(name)
    return groups


def plan(lean, modules, count):
    # The two aggregate roots necessarily join components. They are built
    # only by the final job, together with the full audit and kernel replay.
    replay_plan(lean, modules)
    dependencies = {}
    for name in modules:
        path = lean / (name.replace(".", "/") + ".lean")
        dependencies[name] = {dep for dep in imports_of(path) if project_namespace(dep)}
    return partition(modules, dependencies, count)


if __name__ == "__main__":
    index, count = map(int, sys.argv[1:3])
    if not 0 <= index < count:
        raise SystemExit("Invalid prebuild group index")
    groups = plan(Path(__file__).resolve().parents[1] / "lean", sys.argv[3:], count)
    print(*groups[index], sep="\n")
