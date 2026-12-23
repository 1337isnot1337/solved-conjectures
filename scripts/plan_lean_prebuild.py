"""Keep every connected component of proof imports on one hosted runner."""

from graphlib import TopologicalSorter
from pathlib import Path
import sys

from replay_lean import imports_of, project_namespace, replay_plan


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

    # Equal sizes break ties in registry order, independent of the hash seed.
    if len(components) < count:
        raise ValueError("Too few independent components for this many runners")
    sizes = [0] * count
    owner = {}
    for component in sorted(components, key=len, reverse=True):
        index = sizes.index(min(sizes))
        sizes[index] += len(component)
        owner.update(dict.fromkeys(component, index))
    groups = [[] for _ in sizes]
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
