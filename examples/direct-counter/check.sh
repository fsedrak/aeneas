#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../backends/lean"
lake build Aeneas.Concurrent.CheckedDirect Aeneas.Concurrent.Many Aeneas.Concurrent.PoolProof Aeneas.Concurrent.Ownership --wfail
lake env python3 ../../examples/direct-counter/check.py
