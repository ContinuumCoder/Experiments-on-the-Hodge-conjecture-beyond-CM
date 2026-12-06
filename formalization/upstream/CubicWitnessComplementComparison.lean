import MumfordUpstream.CubicWitnessModificationAnalytic
import MumfordUpstream.CubicRegularAmbient
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.OpenImmersion

/-! The base complement and its literal inverse image on the compact
modification have the same native complex topology. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAmbientTopology CubicProjectiveTopology
open CubicRegularAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev r := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev O := (ambientComplement : Set ambientTop)

private theorem regular_underlying_mem_outside (x : ambientTop) (hx : x ∈ ambientRegularOpen) :
    schemeComplexPoints.underlying (compactAmbientPointHomeomorph x) ∈ witnessModelOutside := by
  change schemeComplexPoints.underlying (compactAmbientPointHomeomorph x) ∉ witnessCompactPoints
  rintro ⟨j, hj⟩
  have h := (underlying_eq_center (compactAmbientPointHomeomorph x) j).mp hj.symm
  rw [Homeomorph.symm_apply_apply] at h
  have hj₀ : compactWitnessSingularPoint j ∈ compactWitnessPoints := by
    fin_cases j <;> simp [compactWitnessSingularPoint, compactWitnessPoints]
  exact hx ⟨compactWitnessSingularPoint j, hj₀, h.symm⟩

/-- The projection from the actual compact modification restricts to a
homeomorphism over any subspace missing both centres. -/
theorem exists_witnessOffCentersHomeomorph (U : Set ambientTop)
    (hU : U ⊆ (ambientRegularOpen : Set ambientTop)) :
    ∃ e : (r h₀ h₁ hA hdet D hD ⁻¹' U) ≃ₜ U,
      ∀ x, (e x).val = r h₀ h₁ hA hdet D hD x.val := by
  let m := M h₀ h₁ hA hdet D hD
  let y := Y h₀ h₁ hA hdet D hD
  let ρ := r h₀ h₁ hA hdet D hD
  let p := witnessCompactModificationProjection h₀ h₁ hA hdet D hD
  let v := Over.mk (m.outside.ι ≫ compactAmbientSchemeOver.hom)
  let a : v ⟶ y := Over.homMk m.outsideInclusion (by
    change m.outsideInclusion ≫ (m.toBase ≫ compactAmbientSchemeOver.hom) = _
    rw [← Category.assoc, m.modelInclusion_toBase true]
    rfl)
  let b : v ⟶ compactAmbientSchemeOver := Over.homMk m.outside.ι rfl
  let : IsOpenImmersion a.left := inferInstanceAs (IsOpenImmersion m.outsideInclusion)
  let : IsOpenImmersion b.left := inferInstanceAs (IsOpenImmersion m.outside.ι)
  have hab : a ≫ p = b := Over.OverMorphism.ext (m.modelInclusion_toBase true)
  let A : Set (schemeComplexPoints y) :=
    schemeComplexPoints.underlying ⁻¹' Set.range a.left
  let B : Set ambientTop :=
    (fun x : ambientTop => schemeComplexPoints.underlying (compactAmbientPointHomeomorph x)) ⁻¹'
      Set.range b.left
  have hA' : ρ ⁻¹' U ⊆ A := by
    intro x hx
    change schemeComplexPoints.underlying x ∈ m.outsideInclusion.opensRange
    rw [← m.outsideInclusion_preimage, m.outside.opensRange_ι]
    change schemeComplexPoints.underlying (schemeComplexPoints.map p x) ∈ witnessModelOutside
    have h := regular_underlying_mem_outside (ρ x) (hU hx)
    change schemeComplexPoints.underlying (compactAmbientPointHomeomorph
      (compactAmbientPointHomeomorph.symm (schemeComplexPoints.map p x))) ∈ witnessModelOutside at h
    simpa only [Homeomorph.apply_symm_apply] using h
  have hB' : U ⊆ B := by
    intro x hx
    change schemeComplexPoints.underlying (compactAmbientPointHomeomorph x) ∈ m.outside.ι.opensRange
    rw [m.outside.opensRange_ι]
    exact regular_underlying_mem_outside x (hU hx)
  let ea := schemeComplexPoints.openImmersionPointHomeomorph a
  let eb := schemeComplexPoints.openImmersionPointHomeomorph b
  let c : (schemeComplexPoints.underlying ⁻¹' Set.range b.left) ≃ₜ B :=
    compactAmbientPointHomeomorph.symm.subtype (fun x => by
      change schemeComplexPoints.underlying x ∈ Set.range b.left ↔
        schemeComplexPoints.underlying
          (compactAmbientPointHomeomorph (compactAmbientPointHomeomorph.symm x)) ∈ Set.range b.left
      rw [Homeomorph.apply_symm_apply])
  let e : A ≃ₜ B := ea.symm.trans (eb.trans c)
  have he (x : A) : (e x).val = ρ x.val := by
    have h := congrArg Subtype.val (ea.apply_symm_apply x)
    change schemeComplexPoints.map a (ea.symm x) = x.val at h
    change compactAmbientPointHomeomorph.symm (schemeComplexPoints.map b (ea.symm x)) =
      compactAmbientPointHomeomorph.symm (schemeComplexPoints.map p x.val)
    rw [← hab, schemeComplexPoints.map_comp, h]
  let iA : (ρ ⁻¹' U) ≃ₜ {x : A // ρ x.val ∈ U} :=
    { toFun := fun x => ⟨⟨x.val, hA' x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let iB : {x : B // x.val ∈ U} ≃ₜ U :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, hB' x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let f := iA.trans ((e.subtype (fun x => by rw [he x])).trans iB)
  exact ⟨f, fun x => he (iA x).val⟩

/-- In particular the exact complement used by the de Rham comparison is
unchanged by the modification. -/
theorem exists_witnessComplementHomeomorph :
    ∃ e : (r h₀ h₁ hA hdet D hD ⁻¹' O) ≃ₜ O,
      ∀ x, (e x).val = r h₀ h₁ hA hdet D hD x.val :=
  exists_witnessOffCentersHomeomorph h₀ h₁ hA hdet D hD
    O ambientComplement_le_regularOpen

#print axioms exists_witnessOffCentersHomeomorph
#print axioms exists_witnessComplementHomeomorph

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
