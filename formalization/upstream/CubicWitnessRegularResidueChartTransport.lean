import MumfordUpstream.CubicWitnessStrictResidueBasis
import MumfordUpstream.CubicWitnessRegularResidueSquare
import MumfordUpstream.AffineCrossingSectionCoordinates
import MumfordUpstream.CartierResidueOpenChartTransport

/-! The compact residue charts restrict to a basis along the original
regular divisor. Their exceptional equation becomes a unit. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev X := witnessRegularAmbientOver
private abbrev f := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev I := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev u := (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev V (U : X.left.affineOpens) : (Y h₀ h₁ hA hdet D hD).left.affineOpens :=
  ⟨(f h₀ h₁ hA hdet D hD).left ''ᵁ U.1, U.2.image_of_isOpenImmersion _⟩

theorem witnessRegularResidueChart_fromCompact
    (hForm : ∀ j, ∃ κ δ : ℂ, ∃ g : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
      κ ≠ 0 ∧ QuarticFaceTests δ g ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ j, p j) ∧
      witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ g + G)
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD))
    (W : X.left.Opens) (x : witnessOriginalRegularOver.left) (hx : i x ∈ W) :
    ∃ U : X.left.affineOpens, i x ∈ U.1 ∧ U.1 ≤ W ∧
      ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
        (c : AffineCrossingData Γ((Y h₀ h₁ hA hdet D hD).left,(V h₀ h₁ hA hdet D hD U).1) ι),
        (I h₀ h₁ hA hdet D hD).ker.ideal (V h₀ h₁ hA hdet D hD U) = Ideal.span {c.g} ∧
        (E h₀ h₁ hA hdet D hD).ideal (V h₀ h₁ hA hdet D hD U) = Ideal.span {c.t} ∧
        IsUnit c.t := by
  let a := f h₀ h₁ hA hdet D hD
  let Z := Y h₀ h₁ hA hdet D hD
  let j := I h₀ h₁ hA hdet D hD
  let x' := u h₀ h₁ hA hdet D hD x
  have hx' : j x' = a.left (i x) := by
    have h := congrArg (fun v => v x) (witnessOriginalRegularDivisorSquare h₀ h₁ hA hdet D hD)
    exact h.symm
  have hW : j x' ∈ a.left ''ᵁ W := ⟨i x,hx,hx'.symm⟩
  obtain ⟨A,_,ι,_,_,z,r,hr,hy,hrW,hℂ,hG,hT,_⟩ :=
    witnessStrictZariskiResidue_in_open h₀ h₁ hA hdet D hD hForm hS (a.left ''ᵁ W) x' hW
  let : IsOpenImmersion r := hr
  obtain ⟨R,hR,c,hg,ht,_⟩ := zariskiCrossing_in_sectionCoordinates Z j.ker
    (E h₀ h₁ hA hdet D hD) z r hℂ hG hT
  have hRW : R.1 ≤ a.left ''ᵁ W := by
    change (R.1 : Set Z.left) ⊆ _
    rw [hR]
    exact hrW
  have hRR : R.1 ≤ a.left.opensRange := hRW.trans (a.left.image_le_opensRange W)
  let U₀ := a.left ⁻¹ᵁ R.1
  have hU₀ : a.left ''ᵁ U₀ = R.1 := by
    change a.left ''ᵁ (a.left ⁻¹ᵁ R.1) = R.1
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hRR]
  have hAff : IsAffineOpen U₀ := (a.left.isAffineOpen_iff_of_isOpenImmersion).mp (hU₀ ▸ R.2)
  let U : X.left.affineOpens := ⟨U₀,hAff⟩
  have hxU : i x ∈ U.1 := by
    change a.left (i x) ∈ R.1
    rw [← hx']
    change j x' ∈ (R.1 : Set Z.left)
    rwa [hR]
  have hUW := Scheme.Hom.preimage_mono (f := a.left) hRW
  rw [Scheme.Hom.preimage_image_eq a.left W] at hUW
  refine ⟨U,hxU,hUW,ι,inferInstance,inferInstance,?_⟩
  let R' := V h₀ h₁ hA hdet D hD U
  have hEq : R' = R := Subtype.ext hU₀
  suffices ∃ d : AffineCrossingData Γ(Z.left,R'.1) ι,
      j.ker.ideal R' = Ideal.span {d.g} ∧
      (E h₀ h₁ hA hdet D hD).ideal R' = Ideal.span {d.t} ∧ IsUnit d.t by
    exact this
  have hUnit : IsUnit c.t := by
    have hCommon : ∃ d : AffineCrossingData Γ(Z.left,R'.1) ι,
        j.ker.ideal R' = Ideal.span {d.g} ∧
        (E h₀ h₁ hA hdet D hD).ideal R' = Ideal.span {d.t} := by
      rw [hEq]
      exact ⟨c,hg,ht⟩
    obtain ⟨d,hdg,hdt⟩ := hCommon
    have hdUnit := principalEquation_isUnit_of_comap_top a U _ d.t hdt
      (witnessExceptional_comap_regularAmbient h₀ h₁ hA hdet D hD)
    have hOne' : (E h₀ h₁ hA hdet D hD).ideal R' = ⊤ :=
      hdt.trans (Ideal.span_singleton_eq_top.mpr hdUnit)
    have hOne : (E h₀ h₁ hA hdet D hD).ideal R = ⊤ := by
      rwa [← hEq]
    exact Ideal.span_singleton_eq_top.mp (ht.symm.trans hOne)
  rw [hEq]
  exact ⟨c,hg,ht,hUnit⟩

#print axioms witnessRegularResidueChart_fromCompact

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
