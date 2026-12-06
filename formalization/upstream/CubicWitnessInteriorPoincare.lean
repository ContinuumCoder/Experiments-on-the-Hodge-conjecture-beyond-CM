import MumfordUpstream.CubicWitnessStrictDimension
import MumfordUpstream.CubicWitnessStrictInteriorImage
import MumfordUpstream.CubicWitnessComplexInterior
import MumfordUpstream.InteriorAnnihilatorComplexification

/-! The kernel of restriction from the actual smooth projective strict
transform is the middle Poincaré annihilator of the compact-support image. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open CompactInteriorOrthogonality
open InteriorAnnihilatorComplexification
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))

private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD hS
private abbrev Y := (V h₀ h₁ hA hdet D hD hS).analyticSpace
private abbrev A := TopCat.of (Y h₀ h₁ hA hdet D hD hS)
private abbrev U := TopCat.of compactWitnessRegularOpen
private abbrev E := witnessStrictInteriorOpen h₀ h₁ hA hdet D hD
private abbrev r := witnessStrictRegularBettiInclusion h₀ h₁ hA hdet D hD
private abbrev Q := ModuleCat.of ℚ ℚ

include hS in
private theorem strictT2 : T2Space
    (schemeComplexPoints (Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD))) :=
  inferInstanceAs (T2Space (Y h₀ h₁ hA hdet D hD hS))

/-- The middle pairing uses the ordinary cap map of this literal projective
strict divisor and its standard complex orientation. -/
def witnessStrictMiddlePairing :
    LinearMap.BilinForm ℚ ((V h₀ h₁ hA hdet D hD hS).rationalCohomology 4) :=
  compactPairing (V h₀ h₁ hA hdet D hD hS).complexDimension (M := Y h₀ h₁ hA hdet D hD hS) 4 4
    (by rw [witnessStrictProjectiveVariety_complexDimension])

/-- A class on the compact strict transform vanishes on the original
regular cubic exactly when it annihilates all extended compact-support
classes for that open. -/
theorem witnessStrictRegularRestriction_eq_zero_iff_orthogonal
    (a : Basic.singularCohomology Q (A h₀ h₁ hA hdet D hD hS) 4) :
    letI := strictT2 h₀ h₁ hA hdet D hD hS
    Functor.singularCohomologyPullback Q (r h₀ h₁ hA hdet D hD) 4 a = 0 ↔
      ∀ v ∈ (interiorExtension (E h₀ h₁ hA hdet D hD) 4).hom.range,
        witnessStrictMiddlePairing h₀ h₁ hA hdet D hD hS a v = 0 := by
  let : T2Space (schemeComplexPoints (Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD))) :=
    strictT2 h₀ h₁ hA hdet D hD hS
  let Y₀ := A h₀ h₁ hA hdet D hD hS
  let V₀ := V h₀ h₁ hA hdet D hD hS
  let O := E h₀ h₁ hA hdet D hD
  let j : U ⟶ Y₀ := r h₀ h₁ hA hdet D hD
  let i : TopCat.of O ⟶ Y₀ := Opens.inclusion' (X := Y₀) O
  let e : U ≅ TopCat.of O := TopCat.isoOfHomeo (witnessStrictInteriorHomeomorph h₀ h₁ hA hdet D hD)
  have hj : e.hom ≫ i = j := by
    apply TopCat.ext
    intro x
    rfl
  have he := restrict_eq_zero_iff_orthogonal_interior V₀.complexDimension (M := V₀.analyticSpace) O 4 4
    (by rw [witnessStrictProjectiveVariety_complexDimension]) a
  refine Iff.trans ?_ he
  change Functor.singularCohomologyPullback Q j 4 a = 0 ↔ Functor.singularCohomologyPullback Q i 4 a = 0
  let f := Functor.singularCohomologyPullback Q e.hom 4
  have hj' : Functor.singularCohomologyPullback Q j 4 = Functor.singularCohomologyPullback Q i 4 ≫ f :=
    (congrArg (fun k => Functor.singularCohomologyPullback Q k 4) hj).symm.trans
      (Functor.singularCohomologyPullback_comp Q e.hom i 4)
  rw [hj', ConcreteCategory.comp_apply]
  let H := Functor.singularCohomologyFunctor Q 4
  let : IsIso f := inferInstanceAs (IsIso (H.map e.hom.op))
  exact ⟨fun h => (ConcreteCategory.bijective_of_isIso f).injective (h.trans f.hom.map_zero.symm),
    fun h => by rw [h,map_zero]⟩

#print axioms witnessStrictRegularRestriction_eq_zero_iff_orthogonal

/-- The same annihilator description holds on the complexified compact
Betti space, with ordinary complex singular pullback on the regular open. -/
theorem witnessStrictComplexRestriction_eq_zero_iff_orthogonal
    (a : ℂ ⊗[ℚ] Basic.singularCohomology Q (A h₀ h₁ hA hdet D hD hS) 4) :
    letI := strictT2 h₀ h₁ hA hdet D hD hS
    let J := r h₀ h₁ hA hdet D hD
    let V₀ := (interiorExtension (E h₀ h₁ hA hdet D hD) 4).hom.range
    Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) J 4
      (singularCohomologyComplexification (A h₀ h₁ hA hdet D hD hS) 4 a) = 0 ↔
      ∀ v ∈ (V₀.subtype.baseChange ℂ).range,
        LinearMap.BilinForm.baseChange ℂ (witnessStrictMiddlePairing h₀ h₁ hA hdet D hD hS) a v = 0 := by
  intro J V₀
  let Y₀ := A h₀ h₁ hA hdet D hD hS
  let j : U ⟶ Y₀ := J
  let C := ModuleCat.of ℂ ℂ
  let cU := singularCohomologyComplexification U 4
  let g := (Functor.singularCohomologyPullback Q j 4).hom.baseChange ℂ
  have hn : Functor.singularCohomologyPullback C j 4 (singularCohomologyComplexification Y₀ 4 a) =
      cU (g a) := singularCohomologyComplexification_naturality j 4 a
  refine Iff.trans ?_ (baseChange_restrict_eq_zero_iff_annihilator
    (witnessStrictMiddlePairing h₀ h₁ hA hdet D hD hS) V₀ (Functor.singularCohomologyPullback Q J 4).hom
      (witnessStrictRegularRestriction_eq_zero_iff_orthogonal h₀ h₁ hA hdet D hD hS) a)
  change Functor.singularCohomologyPullback C j 4 (singularCohomologyComplexification Y₀ 4 a) = 0 ↔ g a = 0
  rw [hn]
  exact ⟨fun h => (singularCohomologyComplexification_injective_of_dualEvaluation U 4)
    (h.trans (cU.map_zero).symm),fun h => h ▸ cU.map_zero⟩

#print axioms witnessStrictComplexRestriction_eq_zero_iff_orthogonal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
