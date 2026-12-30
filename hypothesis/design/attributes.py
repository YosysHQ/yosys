from collections.abc import Collection
from typing import Literal

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy
from pyosys import libyosys as ys

type AttributeName = Literal["keep", "src", "hdlname"]
type Attributes = dict[str, ys.Const]

SELECTED = "selected"  # not a Yosys attribute. RTLIL can't store a selection, and bugpoint has to pass it on

# Few distinct values, so passes often merge objects whose values are equal or overlap
src_locations = st.integers(1, 4).map(lambda line: f"top.v:{line}.1-{line}.9")
scopes = st.sampled_from(["a", "b", "c"])

ATTRIBUTE_VALUES: dict[AttributeName, SearchStrategy[ys.Const]] = {
    "keep": st.just(ys.Const(1)),
    "src": st.lists(src_locations, min_size=1, max_size=3).map(lambda locations: ys.Const("|".join(locations))),
    "hdlname": st.lists(scopes, min_size=1, max_size=3).map(lambda path: ys.Const(" ".join(path))),
}


def attributes(names: Collection[AttributeName], *, select_part: bool) -> SearchStrategy[Attributes]:
    values = {f"\\{name}": ATTRIBUTE_VALUES[name] for name in names}
    selected = {f"\\{SELECTED}": st.just(ys.Const(1))} if select_part else {}
    return st.fixed_dictionaries({}, optional=values | selected)
