import Core.ConeAudit
import Abstractions.ToeplitzOperator

open Lean Elab Command

namespace MetaCodex.Core

/-- `#audit_toeplitz T` audits whether a theorem `T` establishes a
    Toeplitz/circulant spectral bound with a non-vacuous finite-sample witness. -/
elab "#audit_toeplitz " t:ident : command => do
  let env ← getEnv
  let name := t.getId

  unless env.contains name do
    throwError "Unknown constant '{name}'"

  -- Walk the transitive dependency cone
  -- (Assuming walkDependencyCone is available from Core.ConeAudit)
  let deps ← walkDependencyCone name
  let depNames := deps.map (·.name)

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
    logInfo m![msg] {name} does not reference Toeplitz scaffolding."

end MetaCodex.Core
