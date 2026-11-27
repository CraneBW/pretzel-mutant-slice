import Lean
import PretzelCore

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (n, ci) in env.constants.toList do
    if `Pretzel |>.isPrefixOf n then
      if let .axiomInfo _ := ci then throwError "Undischarged declaration {n}"
      if ci.isTheorem then
        let deps ← collectAxioms n
        for d in deps do
          unless [`propext, `Quot.sound].contains d do
            throwError "Unexpected dependency in {n}: {d}"
        checked := checked + 1
  unless checked ≥ 15 do throwError "Incomplete audit ({checked})"
  logInfo m!"Checked {checked} theorem declarations in namespace Pretzel"
