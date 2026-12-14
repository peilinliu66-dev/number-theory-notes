#!/bin/sh
set -eu
lake exe cache get $(awk '/^public import Mathlib/{print $3}' OPL/Liu757/*.lean OPL/Erdos757/*.lean OPL/HenningYeo/*.lean |sort -u)
