#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../backends/lean"
lake build Aeneas.Concurrent.DirectProof --wfail
lake env python3 ../../examples/direct-counter/check.py
