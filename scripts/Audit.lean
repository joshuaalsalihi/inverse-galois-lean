/-
Axiom audit for the verified library.

Checks every declaration defined in a module under `InverseGalois` and fails unless its axioms
are among `propext`, `Classical.choice`, `Quot.sound` (so no `sorry`, which appears as `sorryAx`,
and no `native_decide`, which appears as `Lean.ofReduceBool`).

Run with `lake env lean scripts/Audit.lean` after `lake build`.
-/
import InverseGalois
import InverseGalois.QuotientClosure
import InverseGalois.FiniteAbelian
import InverseGalois.CubicS3
import InverseGalois.SeparableReduction
import InverseGalois.FrobeniusBridge
import InverseGalois.SymmetricGroups
import InverseGalois.DirectProducts
import InverseGalois.ScalarAffine
import InverseGalois.IteratedQuadratics
import InverseGalois.GaloisCertVerifier
import InverseGalois.GaloisCertVerifierA5
import InverseGalois.HilbertIrreducibility
import InverseGalois.DihedralSmall

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`InverseGalois).isPrefixOf mod then
        count := count + 1
        let axs ← liftCoreM <| Lean.collectAxioms name
        for a in axs do
          unless allowed.contains a do
            bad := bad.push (name, a)
  if count == 0 then
    throwError "axiom audit found no declarations: check the imports"
  unless bad.isEmpty do
    throwError m!"axiom audit FAILED: {bad.toList}"
  logInfo m!"axiom audit passed: {count} declarations, axioms ⊆ [propext, Classical.choice, Quot.sound]"
