import MumfordUpstream.CubicWitnessNativePoleCommonBetti
import MumfordUpstream.CubicWitnessRegularAnalyticSquare

/-! The common-open Betti equality restricts to the full original
algebraic complement using its actual homeomorphism. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAmbientTopology CubicProjectiveTopology CubicRegularAmbient
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4100000
set_option maxRecDepth 14000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev A := witnessOriginalComplementOver
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev E := witnessModificationComplementPointHomeomorph h₀ h₁ hA hdet D hD
private abbrev O := (ambientComplement : Set ambientTop)
private abbrev ρ := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev B := ρ h₀ h₁ hA hdet D hD ⁻¹' O
private abbrev W := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev m := witnessCommonOpenTopReadoutHom h₀ h₁ hA hdet D hD
private abbrev k := subspaceMap (ρ h₀ h₁ hA hdet D hD) (A := B h₀ h₁ hA hdet D hD) (B := O) (fun _ hx => hx)
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev A₀ := TopCat.of (schemeComplexPoints A)
private abbrev j : A₀ ⟶ TopCat.of (↥O) :=
  (TopCat.isoOfHomeo (X := TopCat.of (↥O)) (Y := A₀) witnessOriginalComplementHomeomorph).inv

private def originalReadout :
    A₀ ⟶ TopCat.of (↥(B h₀ h₁ hA hdet D hD)) :=
  schemeComplexPointsFunctor.map (inv (p h₀ h₁ hA hdet D hD)) ≫
    (TopCat.isoOfHomeo (E h₀ h₁ hA hdet D hD)).inv

private theorem originalReadout_comp_common :
    originalReadout h₀ h₁ hA hdet D hD ≫ m h₀ h₁ hA hdet D hD =
    witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact (E h₀ h₁ hA hdet D hD).apply_symm_apply
    (schemeComplexPoints.map (inv (p h₀ h₁ hA hdet D hD)) x)

private theorem originalReadout_comp_projection :
    originalReadout h₀ h₁ hA hdet D hD ≫ k h₀ h₁ hA hdet D hD = j := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  let e := E h₀ h₁ hA hdet D hD
  let f := p h₀ h₁ hA hdet D hD
  let y := e.symm (schemeComplexPoints.map (inv f) x)
  apply witnessOriginalComplementHomeomorph.injective
  change witnessOriginalComplementHomeomorph (k h₀ h₁ hA hdet D hD y) =
    witnessOriginalComplementHomeomorph (witnessOriginalComplementHomeomorph.symm x)
  rw [witnessOriginalComplementHomeomorph.apply_symm_apply]
  have hz := (witnessModificationComplementPointHomeomorph_projection h₀ h₁ hA hdet D hD y).symm
  change witnessOriginalComplementHomeomorph (k h₀ h₁ hA hdet D hD y) =
    schemeComplexPoints.map f (e y) at hz
  rw [hz,show e y = schemeComplexPoints.map (inv f) x from e.apply_symm_apply _,
    ← schemeComplexPoints.map_comp, IsIso.inv_hom_id, schemeComplexPoints.map_id]

private abbrev H (X : TopCat.{0}) := Basic.singularCohomology C X 5

theorem witnessOriginalFullPoleBetti_of_commonReadout
    (a : H (TopCat.of (↥(W h₀ h₁ hA hdet D hD)))) (b : H (TopCat.of (↥O)))
    (h : Functor.singularCohomologyPullback C (m h₀ h₁ hA hdet D hD) 5 a =
      Functor.singularCohomologyPullback C (k h₀ h₁ hA hdet D hD) 5 b) :
    Functor.singularCohomologyPullback C (witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD) 5 a =
      Functor.singularCohomologyPullback C j 5 b := by
  have hf := congrArg (Functor.singularCohomologyPullback C (originalReadout h₀ h₁ hA hdet D hD) 5) h
  change ((Functor.singularCohomologyPullback C (m h₀ h₁ hA hdet D hD) 5) ≫
    (Functor.singularCohomologyPullback C (originalReadout h₀ h₁ hA hdet D hD) 5)) a =
    ((Functor.singularCohomologyPullback C (k h₀ h₁ hA hdet D hD) 5) ≫
      (Functor.singularCohomologyPullback C (originalReadout h₀ h₁ hA hdet D hD) 5)) b at hf
  rwa [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp,
    originalReadout_comp_common,originalReadout_comp_projection] at hf

private abbrev Ureg := ambientRegularOpen.inclusion' ⁻¹' O
private abbrev regInclusion := subspaceMap ambientRegularOpen.inclusion' (A := Ureg) (B := O) (fun _ hx => hx)

def witnessOriginalRegularTopologicalComplement :
    schemeComplexPoints A ≃ₜ ↥Ureg where
  toEquiv :=
    { toFun := fun x =>
        let y := witnessOriginalComplementHomeomorph.symm x
        ⟨⟨y.val,ambientComplement_le_regularOpen y.property⟩,y.property⟩
      invFun := fun x => witnessOriginalComplementHomeomorph ⟨x.val.val,x.property⟩
      left_inv := fun x => witnessOriginalComplementHomeomorph.apply_symm_apply x
      right_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        let y : ↥O := ⟨x.val.val,x.property⟩
        change (witnessOriginalComplementHomeomorph.symm (witnessOriginalComplementHomeomorph y)).val = y.val
        exact congrArg (fun z : ↥O => z.val) (witnessOriginalComplementHomeomorph.symm_apply_apply y) }
  continuous_toFun :=
    (continuous_subtype_val.comp witnessOriginalComplementHomeomorph.symm.continuous).subtype_mk _ |>.subtype_mk _
  continuous_invFun := witnessOriginalComplementHomeomorph.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

theorem witnessOriginalRegularTopologicalComplement_comp :
    (TopCat.isoOfHomeo (X := A₀) (Y := TopCat.of (↥Ureg)) witnessOriginalRegularTopologicalComplement).hom ≫
      regInclusion = j := rfl

#print axioms witnessOriginalRegularTopologicalComplement_comp

#print axioms witnessOriginalFullPoleBetti_of_commonReadout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
