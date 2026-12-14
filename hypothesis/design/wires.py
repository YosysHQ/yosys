from collections.abc import Iterable
from dataclasses import dataclass, field

from cells.specs import PortDirection

type WireId = int


@dataclass(frozen=True)
class Wire:
    id: WireId
    width: int
    port: PortDirection | None = None


# Reachability used to be bitmasks, one Python int per wire.
# Changed to this for ease of reading / understanding.
# Switch back if this becomes a performance issue.
@dataclass
class WireGraph:
    wires: list[Wire] = field(default_factory=list)
    ancestors: list[set[WireId]] = field(default_factory=list)  # wires with a comb path to this one
    descendants: list[set[WireId]] = field(default_factory=list)  # wires this one has a comb path to

    def add(self, width: int, port: PortDirection | None = None) -> WireId:
        wire = Wire(len(self.wires), width, port)
        self.wires.append(wire)
        self.ancestors.append(set())
        self.descendants.append(set())
        return wire.id

    def reaches(self, src: WireId, dst: WireId) -> bool:
        return src == dst or src in self.ancestors[dst]

    def add_comb_edge(self, src: WireId, dst: WireId) -> None:
        assert not self.reaches(dst, src), f"comb loop: {dst} already reaches {src}"
        upstream = self.ancestors[src] | {src}
        downstream = self.descendants[dst] | {dst}
        for wire in downstream:
            self.ancestors[wire] |= upstream
        for wire in upstream:
            self.descendants[wire] |= downstream

    def reachable_from(self, wires: Iterable[WireId]) -> set[WireId]:
        return set().union(*(self.descendants[wire] | {wire} for wire in wires))
