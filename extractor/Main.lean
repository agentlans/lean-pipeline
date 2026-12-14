import LeanExtract
open Lean

-- `unsafe` is required to enable running imported initializers / syntax extensions.
unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  LeanExtract.main args
