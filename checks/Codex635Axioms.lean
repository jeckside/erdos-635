import Erdos635
import Codex635Maximum
import Erdos635.Codex635Windows
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  let mut deps : NameSet := {}
  for modName in env.header.moduleNames, modData in env.header.moduleData do
    if (`Erdos635).isPrefixOf modName || modName == `Codex635Maximum then
      modules := modules + 1
      let mut count : Nat := 0
      for ci in modData.constants do
        if let .axiomInfo _ := ci then
          throwError "Local axiom {ci.name}"
        if let .thmInfo _ := ci then
          count := count + 1
          proofs := proofs + 1
        let axioms ← collectAxioms ci.name
        for dep in axioms do
          deps := deps.insert dep
          unless [`propext, `Classical.choice, `Quot.sound].contains dep do
            throwError "Unexpected axiom {dep} in {ci.name}"
        total := total + 1
      logInfo m!"Module {modName} declarations={modData.constants.size} thms={count}"
  unless modules == 54 do
    throwError "Expected 54 project modules, got {modules}"
  logInfo m!"TOTAL modules={modules} declarations={total} thms={proofs} axioms={deps.toList}"
