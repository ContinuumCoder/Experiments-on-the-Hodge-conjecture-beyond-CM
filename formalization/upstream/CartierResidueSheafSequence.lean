import MumfordUpstream.CartierCrossingResidueExact
import MumfordUpstream.CartierResidueAwaySections
import MumfordUpstream.ModuleSheafBasisExactness

/-! The residue sequence for actual Cartier logarithmic sheaves. The
basis consists of crossing charts and affine charts off the strict divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (E : Y.left.IdealSheafData)

private abbrev H {Z : Scheme.{0}} (I : Z.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Y.left.IdealSheafData) (h : H I) (q : ℕ) := cartierLogModule Y I.subschemeι q h
private abbrev strictLog (h : H (E.comap i)) (q : ℕ) :=
  cartierLogModule (Over.mk (i ≫ Y.hom)) (E.comap i).subschemeι q h
private abbrev P (h : H (E.comap i)) (q : ℕ) :=
  (Scheme.Modules.pushforward i).obj (strictLog Y i E h q)

abbrev CartierResidueChart := CartierCrossingSectionChart Y i E ⊕
  {U : AdditionalDivisorChart Y E i.ker // i ⁻¹ᵁ U.U.1 = ⊥}

variable {Y i E}

abbrev CartierResidueChart.additional : CartierResidueChart Y i E → AdditionalDivisorChart Y E i.ker
  | .inl U => U.additional
  | .inr U => U.val

abbrev CartierResidueChart.openSet (U : CartierResidueChart Y i E) : Y.left.Opens := U.additional.U.1

theorem cartierResidueChart_isBasis
    (hAdditional : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
    (hCrossing : ∀ (W : Y.left.Opens) (x : D), i x ∈ W →
      ∃ U : CartierCrossingSectionChart Y i E, i x ∈ U.U.1 ∧ U.U.1 ≤ W) :
    Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  by_cases hr : x ∈ Set.range i
  · obtain ⟨z,rfl⟩ := hr
    obtain ⟨U,hxU,hUW⟩ := hCrossing W z hx
    exact ⟨U.U.1,⟨Sum.inl U,rfl⟩,hxU,hUW⟩
  · let V : Y.left.Opens := ⟨(Set.range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hxV : x ∈ W ⊓ V := ⟨hx,hr⟩
    obtain ⟨_,⟨U,rfl⟩,hxU,hUV⟩ := Opens.isBasis_iff_nbhd.mp hAdditional hxV
    have hEmpty : i ⁻¹ᵁ U.U.1 = ⊥ := by
      ext z
      constructor
      · intro hz
        exact ((hUV hz).2 ⟨z,rfl⟩).elim
      · intro hz
        exact hz.elim
    exact ⟨U.U.1,⟨Sum.inr ⟨U,hEmpty⟩,rfl⟩,hxU,hUV.trans inf_le_left⟩

variable (hT : H (i.ker*E)) (hD : H (E.comap i)) (q : ℕ)

def CartierResidueChart.residue (U : CartierResidueChart Y i E) :
    (L Y (i.ker*E) hT (q+1)).val.obj (op U.openSet) ⟶ (P Y i E hD q).val.obj (op U.openSet) :=
  match U with
  | .inl U => U.residue hT hD q
  | .inr _ => 0

omit [IsClosedImmersion i] in
private theorem preimage_eq_bot_of_subset {U V : Y.left.Opens} (h : V ≤ U)
    (hU : i ⁻¹ᵁ U = ⊥) : i ⁻¹ᵁ V = ⊥ := by
  apply le_antisymm _ bot_le
  exact ((TopologicalSpace.Opens.map i.base).monotone h).trans hU.le

private theorem CartierResidueChart.residue_restrict (U V : CartierResidueChart Y i E)
    (hVU : V.openSet ≤ U.openSet) (x : (L Y (i.ker*E) hT (q+1)).val.obj (op U.openSet)) :
    V.residue hT hD q ((L Y (i.ker*E) hT (q+1)).val.map (homOfLE hVU).op x) =
      (P Y i E hD q).val.map (homOfLE hVU).op (U.residue hT hD q x) := by
  cases V with
  | inr V =>
    let := closedPushforward_sections_subsingleton i (strictLog Y i E hD q) V.val.U.1 V.property
    exact Subsingleton.elim _ _
  | inl V =>
    cases U with
    | inl U => exact U.residue_restrict hT hD q V hVU x
    | inr U =>
      have hV : i ⁻¹ᵁ V.U.1 = ⊥ := preimage_eq_bot_of_subset hVU U.property
      let := closedPushforward_sections_subsingleton i (strictLog Y i E hD q) V.U.1 hV
      exact Subsingleton.elim _ _

variable (hBasis : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))

/-- The global residue morphism into the actual closed pushforward. -/
def cartierResidueSheafMap : L Y (i.ker*E) hT (q+1) ⟶ P Y i E hD q :=
  ModuleSheafBasisGluing.glue (fun U : CartierResidueChart Y i E => U.openSet) hBasis _ _
    (CartierResidueChart.residue hT hD q) (fun U V h x => U.residue_restrict hT hD q V h x)

theorem cartierResidueSheafMap_app (U : CartierResidueChart Y i E)
    (x : (L Y (i.ker*E) hT (q+1)).val.obj (op U.openSet)) :
    (cartierResidueSheafMap hT hD q hBasis).val.app (op U.openSet) x = U.residue hT hD q x :=
  ModuleSheafBasisGluing.glue_app _ hBasis _ _ _ _ U x

variable (hE : H E)
  (hAdditional : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))

theorem CartierResidueChart.exact_sections (U : CartierResidueChart Y i E) :
    let f := (cartierLogAdditionalDivisorInclusion hE hT (q+1) hAdditional).val.app (op U.openSet)
    let r := U.residue hT hD q
    Function.Injective f ∧ Function.Exact f r ∧ Function.Surjective r := by
  cases U with
  | inl U => exact U.exact_sections hE hT hD q hAdditional
  | inr V =>
    let U := V.val
    let : Subsingleton ((P Y i E hD q).val.obj (op U.U.1)) :=
      closedPushforward_sections_subsingleton i _ U.U.1 V.property
    have hg : IsUnit U.g := Ideal.span_singleton_eq_top.mp
      (U.g_principal.symm.trans (closedImmersion_ideal_eq_top_of_empty_preimage i U.U V.property))
    let f := (cartierLogAdditionalDivisorInclusion hE hT (q+1) hAdditional).val.app (op U.U.1)
    let β := U.base.sections hE (q+1)
    let α := U.total.sections hT (q+1)
    let g := logNumeratorAdditionalDivisor (q+1) U.g U.t
    have hF (w : _) : f (β w) = α (g w) := cartierLogAdditionalDivisorInclusion_app hE hT (q+1) hAdditional U w
    have hG := logNumeratorAdditionalDivisor_bijective_of_isUnit (q+1) U.g U.t hg
    have hinj : Function.Injective f := by
      intro x y h
      obtain ⟨w,rfl⟩ := β.surjective x
      obtain ⟨v,rfl⟩ := β.surjective y
      rw [hF,hF] at h
      exact congrArg β (hG.1 (α.injective h))
    have hsurj : Function.Surjective f := by
      intro x
      obtain ⟨v,rfl⟩ := α.surjective x
      obtain ⟨w,rfl⟩ := hG.2 v
      exact ⟨β w,hF w⟩
    refine ⟨hinj,fun x => ⟨fun _ => hsurj x,fun _ => Subsingleton.elim _ _⟩,
      fun x => ⟨0, Subsingleton.elim _ _⟩⟩

def cartierResidueSheafSequence : ShortComplex Y.left.Modules :=
  ShortComplex.mk (cartierLogAdditionalDivisorInclusion hE hT (q+1) hAdditional)
    (cartierResidueSheafMap hT hD q hBasis) (by
      apply ModuleSheafBasisGluing.hom_ext _ hBasis _ _
      intro U x
      change (cartierResidueSheafMap hT hD q hBasis).val.app (op U.openSet)
        ((cartierLogAdditionalDivisorInclusion hE hT (q+1) hAdditional).val.app (op U.openSet) x) = 0
      rw [cartierResidueSheafMap_app]
      exact (U.exact_sections hT hD q hE hAdditional).2.1.apply_apply_eq_zero x)

theorem cartierResidueSheafSequence_shortExact :
    (cartierResidueSheafSequence hT hD q hBasis hE hAdditional).ShortExact := by
  let S := cartierResidueSheafSequence hT hD q hBasis hE hAdditional
  have hG (U : CartierResidueChart Y i E) : (S.g.val.app (op U.openSet) : _ → _) = U.residue hT hD q :=
    funext (cartierResidueSheafMap_app hT hD q hBasis U)
  apply ModuleSheafBasisGluing.shortExact_of_basisSections _ hBasis S
  · intro U
    exact (U.exact_sections hT hD q hE hAdditional).1
  · intro U
    rw [hG]
    exact (U.exact_sections hT hD q hE hAdditional).2.1
  · intro U
    rw [hG]
    exact (U.exact_sections hT hD q hE hAdditional).2.2

#print axioms cartierResidueSheafMap_app
#print axioms cartierResidueSheafSequence_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
