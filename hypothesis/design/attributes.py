from collections.abc import Collection
from typing import Literal

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy
from pyosys import libyosys as ys

type AttributeName = Literal["keep", "src", "hdlname"]
type Attributes = dict[str, ys.Const]

# Few distinct values, so passes often merge objects whose values are equal or overlap
src_locations = st.integers(1, 4).map(lambda line: f"top.v:{line}.1-{line}.9")
scopes = st.sampled_from(["a", "b", "c"])

ATTRIBUTE_VALUES: dict[AttributeName, SearchStrategy[ys.Const]] = {
    "keep": st.just(ys.Const(1)),
    "src": st.lists(src_locations, min_size=1, max_size=3).map(lambda locations: ys.Const("|".join(locations))),
    "hdlname": st.lists(scopes, min_size=1, max_size=3).map(lambda path: ys.Const(" ".join(path))),
}


def attributes(names: Collection[AttributeName]) -> SearchStrategy[Attributes]:
    return st.fixed_dictionaries({}, optional={f"\\{name}": ATTRIBUTE_VALUES[name] for name in names})
