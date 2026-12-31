-- Run against fresh modules from a scratch directory, not the example fixture.
import PoolSource
import PoolProgram
open Aeneas.Concurrent.Orchestration Aeneas.Concurrent.PoolLayout extracted_pool

private def actual : Parameters := (parameters source).get (by decide +kernel)

theorem validates : checked source = some program := exact_layout actual

theorem agrees (s fault r) :
    SourceReturns source s fault r ↔ Returns program s fault r :=
  simulation validates s fault r
