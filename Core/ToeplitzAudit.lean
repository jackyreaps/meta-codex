import Core.ConeAudit
import Abstractions.ToeplitzOperator

open Lean Elab Command

namespace MetaCodex.Core

/-- Recursively walks the dependency cone of a constant using Lean core APIs. -/
partial def getTransitiveDeps (env : Environment) (n : Name) (visited : List Name := []) (fuel : Nat := 10000) : List Name :=
  if fuel == 0 then visited
  else if visited.contains n then visited
  else
    let visited := n :: visited
    match env.find? n with
    | none => visited
    | some info =>
      let valDeps := match info.value? (allowOpaque := true) with
        | some v => v.getUsedConstants.toList
        | none => []
      let typeDeps := info.type.getUsedConstants.toList
      let deps := valDeps ++ typeDeps
      deps.foldl (init := visited) (fun acc d => getTransitiveDeps env d acc (fuel - 1))

/-- `#audit_toeplitz T` audits whether a theorem `T` establishes a
    Toeplitz/circulant spectral bound with a non-vacuous finite-sample witness. -/
elab "#audit_toeplitz " t:ident : command => do
  let env ← getEnv
  let name := t.getId

  unless env.contains name do
    throwError "Unknown constant '{name}'"

  -- Walk the transitive dependency cone
  let depNames := getTransitiveDeps env name

  -- Check for the structural components
  let hasCert := depNames.any fun c => c.getPrefix == `MetaCodex.Abstractions.ToeplitzSpectralCertificate
  let hasConc := depNames.any fun c => c.getPrefix == `MetaCodex.Abstractions.FiniteSampleConcentration
  let hasControl := depNames.any fun c => c == `MetaCodex.Abstractions.HasEffectiveToeplitzControl
  let hasNormThm := depNames.any fun c => c == `MetaCodex.Abstractions.toeplitz_norm_le_spectral_envelope

  -- Reporting logic
  if hasControl then
    logInfo m!"[CLEAN CONE] {name} explicitly invokes `HasEffectiveToeplitzControl`."
  else if hasCert && !hasConc then
    logWarning m!"[SCOPE BOUNDARY] {name} uses `ToeplitzSpectralCertificate` but omits `FiniteSampleConcentration`. The bound is deterministic only."
  else if hasConc && !hasCert then
    logWarning m!"[OPAQUE BOUNDARY] {name} uses `FiniteSampleConcentration` without `ToeplitzSpectralCertificate`."
  else if hasNormThm then
    logWarning m!"[OPAQUE BOUNDARY] {name} references the norm transfer theorem but lacks the full certificate structure."
  else
    logInfo m!"[CLEAN] {name} does not reference Toeplitz scaffolding."

end MetaCodex.Core
