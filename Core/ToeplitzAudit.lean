import Core.ConeAudit
import Abstractions.ToeplitzOperator

open Lean Elab Command

namespace MetaCodex.Core

/-- `#audit_toeplitz T` audits whether a theorem `T` establishes a
    Toeplitz/circulant spectral bound with a non-vacuous finite-sample witness. -/
elab "#audit_toeplitz " t:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let env ← getEnv

  let deps := walkDependencyCone env name
  let depNames := deps.toList

  let hasCert := depNames.any fun c => c.getPrefix == ``MetaCodex.Abstractions.ToeplitzSpectralCertificate
  let hasConc := depNames.any fun c => c.getPrefix == ``MetaCodex.Abstractions.FiniteSampleConcentration
  let hasControl := depNames.any fun c => c == ``MetaCodex.Abstractions.HasEffectiveToeplitzControl
  let hasNormThm := depNames.any fun c => c == ``MetaCodex.Abstractions.toeplitz_norm_le_spectral_envelope

  if hasControl then
    logInfo m!"[CLEAN CONE] `{name}` explicitly invokes `HasEffectiveToeplitzControl`."
  else if hasCert && !hasConc then
    logWarning m!"[SCOPE BOUNDARY] `{name}` uses `ToeplitzSpectralCertificate` without `FiniteSampleConcentration` (deterministic envelope only)."
  else if hasConc && !hasCert then
    logWarning m!"[OPAQUE BOUNDARY] `{name}` uses `FiniteSampleConcentration` without `ToeplitzSpectralCertificate`."
  else if hasNormThm then
    logWarning m!"[OPAQUE BOUNDARY] `{name}` references `toeplitz_norm_le_spectral_envelope` without a certificate witness."
  else
    logInfo m!"[CLEAN] `{name}` does not reference Toeplitz scaffolding."

end MetaCodex.Core
