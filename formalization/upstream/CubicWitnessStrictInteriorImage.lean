import MumfordUpstream.CubicWitnessInteriorLift
import MumfordUpstream.CompactInteriorOrthogonality
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph

/-! On the actual compact strict transform, the compact-support extension
image restricts to exactly the established intrinsic intersection group. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open CubicProjectiveTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open CompactInteriorOrthogonality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev U := TopCat.of compactWitnessRegularOpen
private abbrev Y := TopCat.of (schemeComplexPoints (Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)))
private abbrev j := witnessStrictRegularBettiInclusion h₀ h₁ hA hdet D hD

private theorem witnessStrictRegularBettiInclusion_isOpenEmbedding : IsOpenEmbedding (j h₀ h₁ hA hdet D hD) :=
  (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion
    (witnessOriginalRegularIntoStrict h₀ h₁ hA hdet D hD)).comp witnessOriginalRegularPointHomeomorph.isOpenEmbedding

/-- The strict-transform regular analytic open defined by the literal
original regular-locus immersion. -/
def witnessStrictInteriorOpen : Opens (Y h₀ h₁ hA hdet D hD) :=
  ⟨Set.range (j h₀ h₁ hA hdet D hD), (witnessStrictRegularBettiInclusion_isOpenEmbedding h₀ h₁ hA hdet D hD).isOpen_range⟩

def witnessStrictInteriorHomeomorph : U ≃ₜ witnessStrictInteriorOpen h₀ h₁ hA hdet D hD :=
  (witnessStrictRegularBettiInclusion_isOpenEmbedding h₀ h₁ hA hdet D hD).isEmbedding.toHomeomorph

/-- Extension from the regular analytic open of the strict transform,
followed by restriction to the original open, has precisely the image of
the middle intersection group. -/
theorem witnessStrictInteriorExtension_image_eq_IH4
    [T2Space (Y h₀ h₁ hA hdet D hD)] :
    (interiorExtension (witnessStrictInteriorOpen h₀ h₁ hA hdet D hD) 4 ≫
      Functor.singularCohomologyPullback Q (j h₀ h₁ hA hdet D hD) 4).hom.range =
      compactWitnessIH4ToRegularBetti.hom.range := by
  let Y₀ := Y h₀ h₁ hA hdet D hD
  let T := witnessStrictInteriorOpen h₀ h₁ hA hdet D hD
  let E := witnessStrictInteriorHomeomorph h₀ h₁ hA hdet D hD
  let e : U ≅ TopCat.of T := TopCat.isoOfHomeo E
  let J : U ⟶ Y₀ := j h₀ h₁ hA hdet D hD
  let i : TopCat.of T ⟶ Y₀ := Opens.inclusion' (X := Y₀) T
  let a := compactSupportedCohomologyHomeomorphIso Q (X := U) (Y := TopCat.of T) E 4
  have hj : e.hom ≫ i = J := by
    apply TopCat.ext
    intro x
    rfl
  have h : interiorExtension T 4 ≫ Functor.singularCohomologyPullback Q J 4 =
      a.hom ≫ compactSupportedCohomologyForget Q U 4 := by
    let p := Functor.singularCohomologyPullback Q e.hom 4
    let q := Functor.singularCohomologyPullback Q i 4
    let b := compactSupportOpenExtension (X := Y₀) T 4
    let c := compactSupportedCohomologyForget Q Y₀ 4
    let f := compactSupportedCohomologyForget Q (TopCat.of T) 4
    have hJ : Functor.singularCohomologyPullback Q J 4 = q ≫ p :=
      (congrArg (fun k => Functor.singularCohomologyPullback Q k 4) hj).symm.trans
        (Functor.singularCohomologyPullback_comp Q e.hom i 4)
    have hq : b ≫ c ≫ q = f := compactSupportOpenExtension_forget_restrict T 4
    change (b ≫ c) ≫ Functor.singularCohomologyPullback Q J 4 = _
    calc
      _ = (b ≫ c ≫ q) ≫ p := by rw [hJ]; simp only [Category.assoc]
      _ = f ≫ p := congrArg (· ≫ p) hq
      _ = _ := (compactSupportedCohomologyHomeomorphIso_forget Q (X := U) (Y := TopCat.of T) E 4).symm
  rw [h, compactWitnessIH4ToRegularBetti_range_eq_compactSupport]
  ext z
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨a.hom c,rfl⟩
  · rintro ⟨c,rfl⟩
    refine ⟨a.inv c,?_⟩
    rw [ConcreteCategory.comp_apply,a.inv_hom_id_apply]
    rfl

#print axioms witnessStrictInteriorExtension_image_eq_IH4

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
