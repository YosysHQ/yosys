from dataclasses import dataclass

from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy

from cells.draw import EnabledCells, swarm_enabled_cells
from config import DesignConfig, State


@dataclass(frozen=True)
class DesignSettings:
    cells: EnabledCells
    undriven_state: State
    undriven_as_inputs: bool
    unread_as_outputs: bool


def design_settings(config: DesignConfig) -> SearchStrategy[DesignSettings]:
    return st.builds(
        DesignSettings,
        cells=swarm_enabled_cells(config),
        undriven_state=config.undriven_state,
        undriven_as_inputs=config.undriven_as_inputs,
        unread_as_outputs=config.unread_as_outputs,
    )
