from dataclasses import dataclass

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy

from cells.draw import EnabledCells, swarm_enabled_cells
from config import DesignConfig, State
from design.attributes import AttributeName


@dataclass(frozen=True)
class DesignSettings:
    cells: EnabledCells
    attributes: list[AttributeName]
    undriven_state: State
    undriven_as_inputs: bool
    unread_as_outputs: bool
    concats_as_wires: bool
    prefer_whole_wires: bool
    select_part: bool


def design_settings(config: DesignConfig) -> SearchStrategy[DesignSettings]:
    return st.builds(
        DesignSettings,
        cells=swarm_enabled_cells(config),
        attributes=config.enabled_attributes(),
        undriven_state=config.undriven_state,
        undriven_as_inputs=config.undriven_as_inputs,
        unread_as_outputs=config.unread_as_outputs,
        concats_as_wires=config.concats_as_wires,
        prefer_whole_wires=config.prefer_whole_wires,
        select_part=config.select_part,
    )
