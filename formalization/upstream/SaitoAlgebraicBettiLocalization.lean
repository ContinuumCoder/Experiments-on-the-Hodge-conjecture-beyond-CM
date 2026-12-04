import MumfordUpstream.CubicWitnessCompactAnalyticDivisor
import MumfordUpstream.CubicNativeFilteredPoleReduction

/-! The ordinary Betti localization boundary of an algebraic closed
pair, and Saito's strictness statement for its mixed Hodge filtration. -/

namespace MumfordUpstream.SaitoAlgebraicBettiLocalization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev complexBase := Spec (.of ℂ)

/-- The closed algebraic pair underlying a Betti localization sequence. -/
structure AlgebraicPair (Y : TopCat.{0}) (U : Set Y) where
  ambient : Over complexBase
  support : Over complexBase
  inclusion : support ⟶ ambient
  closed : IsClosedImmersion inclusion.left
  coordinates : Y ≃ₜ schemeComplexPoints ambient
  complement : U = coordinates ⁻¹' (Set.range (schemeComplexPoints.map inclusion))ᶜ

abbrev complementCohomology (Y : TopCat.{0}) (U : Set Y) (n : ℕ) :=
  Basic.singularCohomology C (TopCat.of U) n

abbrev supportedCohomology (Y : TopCat.{0}) (U : Set Y) (n : ℕ) :=
  RelativeSequence.relativeSingularCohomology C Y U n

/-- The Hodge filtration of the canonical mixed Hodge structures on
ordinary complex Betti cohomology of the complement and on cohomology
with support. The index is the decreasing Hodge index. -/
structure HodgeFiltrationReadout where
  onComplement : ∀ {Y : TopCat.{0}} {U : Set Y}, AlgebraicPair Y U →
    (n : ℕ) → ℤ → Submodule ℂ (complementCohomology Y U n)
  onSupport : ∀ {Y : TopCat.{0}} {U : Set Y}, AlgebraicPair Y U →
    (n : ℕ) → ℤ → Submodule ℂ (supportedCohomology Y U n)

/-- Strictness of the ordinary localization boundary for the canonical
mixed Hodge filtration, applied to any closed algebraic pair. -/
def LocalizationStrict (H : HodgeFiltrationReadout) : Prop :=
  ∀ {Y : TopCat.{0}} {U : Set Y} (P : AlgebraicPair Y U) (n : ℕ) (p : ℤ),
    let δ := RelativeSequence.relativeCohomologyConnecting C Y U n
    (H.onComplement P n p).map δ.hom = H.onSupport P (n + 1) p ⊓ δ.hom.range

open MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology

/-- The complement and supporting divisor in the witness localization
are the actual algebraic cubic and its projective ambient space. -/
def compactWitnessAlgebraicPair : AlgebraicPair ambientTop (ambientComplement : Set ambientTop) where
  ambient := compactAmbientSchemeOver
  support := compactWitnessSchemeOver
  inclusion := compactWitnessSchemeInclusion
  closed := compactWitnessSchemeInclusion_closed
  coordinates := compactAmbientPointHomeomorph
  complement := by
    ext x
    change x ∉ Set.range witnessInclusion ↔
      compactAmbientPointHomeomorph x ∉ Set.range (schemeComplexPoints.map compactWitnessSchemeInclusion)
    exact (not_congr (compactAmbientPointHomeomorph_mem_witness x)).symm

/-- The standard strictness theorem is applied to the actual
degree-five boundary and the fourth Hodge level. -/
theorem compactWitnessLocalizationStrict (H : HodgeFiltrationReadout) (hH : LocalizationStrict H) :
    let δ := RelativeSequence.relativeCohomologyConnecting C ambientTop
      (ambientComplement : Set ambientTop) 5
    (H.onComplement compactWitnessAlgebraicPair 5 4).map δ.hom =
      H.onSupport compactWitnessAlgebraicPair 6 4 ⊓ δ.hom.range :=
  hH compactWitnessAlgebraicPair 5 4

#print axioms compactWitnessAlgebraicPair
#print axioms compactWitnessLocalizationStrict

end
end MumfordUpstream.SaitoAlgebraicBettiLocalization
