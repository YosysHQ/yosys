from collections import defaultdict
from collections.abc import Iterable
from dataclasses import dataclass, field

from pyosys import libyosys as ys


def wire_sets() -> defaultdict[ys.Wire, set[ys.Wire]]:
    return defaultdict(set)


@dataclass
class CombGraph:
    ancestors: defaultdict[ys.Wire, set[ys.Wire]] = field(default_factory=wire_sets)
    descendants: defaultdict[ys.Wire, set[ys.Wire]] = field(default_factory=wire_sets)

    def add_edge(self, source: ys.Wire, sink: ys.Wire) -> None:
        upstream = self.ancestors[source] | {source}
        downstream = self.descendants[sink] | {sink}
        assert upstream.isdisjoint(downstream), f"comb loop: {sink} already reaches {source}"
        for wire in downstream:
            self.ancestors[wire] |= upstream
        for wire in upstream:
            self.descendants[wire] |= downstream

    def reachable_from(self, wires: Iterable[ys.Wire]) -> set[ys.Wire]:
        return set().union(*(self.descendants[wire] | {wire} for wire in wires))
