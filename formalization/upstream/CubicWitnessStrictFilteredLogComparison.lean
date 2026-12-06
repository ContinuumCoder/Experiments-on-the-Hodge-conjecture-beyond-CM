import MumfordUpstream.CubicWitnessStrictFilteredOpen
import MumfordUpstream.CubicWitnessStrictBoundaryLogForms
import MumfordUpstream.CartierLogDifferentialBasis
import MumfordUpstream.CartierFilteredDeRhamComparison
import MumfordUpstream.CartierRegularNumeratorOpenIso
import OAI.AlgebraicTopology.Sheaf.OpenRestriction

/-! The actual projective F³ algebraic de Rham complex of the
strict transform maps to its native Cartier logarithmic complex. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

attribute [local instance] AlgebraicExteriorModuleSheaf.sectionAlgebra

private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev A := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD
private abbrev U := witnessStrictRegularOpen h₀ h₁ hA hdet D hD
private abbrev hI := witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD

private theorem strictChartBasis (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) :
    Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (X h₀ h₁ hA hdet D hD)
      (A h₀ h₁ hA hdet D hD) => V.U.1)) := by
  let Z := X h₀ h₁ hA hdet D hD
  let : Smooth Z.hom := hS
  exact affineLogDifferentialChart_isBasis Z _ (witnessStrictBoundaryIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD)

private abbrev F := complexDeRhamSheafForget (X h₀ h₁ hA hdet D hD)

/-- The integer-indexed F³ logarithmic complex on the actual compact
strict transform. -/
def witnessStrictBoundaryLogF3 (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} (X h₀ h₁ hA hdet D hD).left) ℤ :=
  (HodgeFiltration.brutal
    (cartierLogSheafComplex (Z := X h₀ h₁ hA hdet D hD) (I := A h₀ h₁ hA hdet D hD) (hI h₀ h₁ hA hdet D hD)
      (strictChartBasis h₀ h₁ hA hdet D hD hS)) 3).extend (ComplexShape.embeddingUpIntGE 0)

/-- The actual F³ algebraic de Rham complex of the projective
strict transform maps into the corresponding native logarithmic complex. -/
def witnessStrictFilteredLogComparison (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) :
    ((F h₀ h₁ hA hdet D hD).mapHomologicalComplex (.up ℤ)).obj
      (algebraicTruncationComplexInt (witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS).toOver 3) ⟶
    witnessStrictBoundaryLogF3 h₀ h₁ hA hdet D hD hS :=
  cartierLogFromAlgebraicTruncation (Z := X h₀ h₁ hA hdet D hD) (I := A h₀ h₁ hA hdet D hD)
    (hI h₀ h₁ hA hdet D hD)
    (strictChartBasis h₀ h₁ hA hdet D hD hS) 3

private abbrev R :=
  (U h₀ h₁ hA hdet D hD).isOpenEmbedding.sheafPullback AddCommGrpCat.{0}

/-- The comparison restricts along the exact open over the original
regular locus. -/
def witnessStrictFilteredLogComparison_regular
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) :=
  letI : (R h₀ h₁ hA hdet D hD).Additive :=
    OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.openSheafRestriction_additive
      (TopCat.of (X h₀ h₁ hA hdet D hD).left) (U h₀ h₁ hA hdet D hD)
  ((R h₀ h₁ hA hdet D hD).mapHomologicalComplex (.up ℤ)).map
    (witnessStrictFilteredLogComparison h₀ h₁ hA hdet D hD hS)

/-- The strict boundary has empty inverse image over the regular
open used in the projective filtered restriction. -/
theorem witnessStrictBoundary_preimage_regular_empty :
    (A h₀ h₁ hA hdet D hD).subschemeι ⁻¹ᵁ U h₀ h₁ hA hdet D hD = ⊥ := by
  let E := A h₀ h₁ hA hdet D hD
  let j := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
  let m := witnessCompactModification h₀ h₁ hA hdet D hD
  apply le_antisymm ?_ bot_le
  intro x hx
  have hmem : E.subschemeι x ∈ (E.support :
      Set (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x,rfl⟩
  change E.subschemeι x ∈ (((compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).comap j).support :
    Set (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD)) at hmem
  rw [Scheme.IdealSheafData.support_comap] at hmem
  change j (E.subschemeι x) ∈ (((compactCubicCenterIdeal h₀ h₁ hA hdet D).comap m.toBase).radical.support :
    Set m.globalModel) at hmem
  rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap] at hmem
  change m.toBase (j (E.subschemeι x)) ∈ ((compactCubicCenterIdeal h₀ h₁ hA hdet D).support :
    Set cubicAmbientScheme) at hmem
  rw [compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD] at hmem
  change m.toBase (j (E.subschemeι x)) ∈ witnessModelOutside at hx
  exact hx hmem

/-- On the regular open, the graded comparison identifies the
ordinary and logarithmic coefficient sheaves in every degree. -/
theorem witnessStrictFilteredLogCoefficient_regular_isIso
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) (q : ℕ) :
    IsIso ((Scheme.Modules.restrictFunctor (U h₀ h₁ hA hdet D hD).ι).map
      (cartierRegularNumeratorInclusion (Z := X h₀ h₁ hA hdet D hD) (I := A h₀ h₁ hA hdet D hD)
        (hI h₀ h₁ hA hdet D hD)
        (strictChartBasis h₀ h₁ hA hdet D hD hS) q)) := by
  let Z := X h₀ h₁ hA hdet D hD
  let : Smooth Z.hom := hS
  exact cartierRegularNumeratorInclusion_restrict_isIso (Z := Z) (I := A h₀ h₁ hA hdet D hD)
    (hI h₀ h₁ hA hdet D hD)
    (strictChartBasis h₀ h₁ hA hdet D hD hS) q (U h₀ h₁ hA hdet D hD)
    (witnessStrictBoundary_preimage_regular_empty h₀ h₁ hA hdet D hD)

/-- In the two degrees of the strict F³ residue target, the
comparison is the literal numerator multiplication on the chart. -/
theorem witnessStrictFilteredLogCoefficient_section
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))
    (q : ℕ) (V : AffineLogDifferentialChart (X h₀ h₁ hA hdet D hD) (A h₀ h₁ hA hdet D hD))
    (w : exteriorForms (X h₀ h₁ hA hdet D hD) q (op V.U.1)) :
    (cartierRegularNumeratorInclusion (Z := X h₀ h₁ hA hdet D hD) (I := A h₀ h₁ hA hdet D hD)
      (hI h₀ h₁ hA hdet D hD)
      (strictChartBasis h₀ h₁ hA hdet D hD hS) q).val.app (op V.U.1)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (X h₀ h₁ hA hdet D hD).left.ringCatSheaf.obj)).unit.app
        (exteriorModulePresheaf (X h₀ h₁ hA hdet D hD) q)).app (op V.U.1) w) =
      V.sections (hI h₀ h₁ hA hdet D hD) q (regularLogNumerator q V.t w) :=
  cartierRegularNumeratorInclusion_unit (Z := X h₀ h₁ hA hdet D hD) (I := A h₀ h₁ hA hdet D hD)
    (hI h₀ h₁ hA hdet D hD)
    (strictChartBasis h₀ h₁ hA hdet D hD hS) q V w

#print axioms witnessStrictFilteredLogComparison
#print axioms witnessStrictFilteredLogComparison_regular
#print axioms witnessStrictFilteredLogCoefficient_regular_isIso
#print axioms witnessStrictFilteredLogCoefficient_section

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
