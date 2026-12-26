#!/bin/sh

root=$(realpath "$(dirname "${BASH_SOURCE[0]:-$0}")/..")
sh -c "cd '$root' && uv sync --all-packages && cmake --preset hypothesis && cmake --build --preset hypothesis -j$(nproc) && cmake --install build-hypothesis"
export PYTHONPATH="$root/build-hypothesis/python"
