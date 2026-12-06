import MumfordUpstream.OddInteriorAnnihilator
import MumfordUpstream.OddInteriorHodgeLift
import MumfordUpstream.PureOddRestrictionKernel
import MumfordUpstream.ProjectiveOpenInteriorHodge
import MumfordUpstream.FourfoldExtremeHodgeVanishing
import MumfordUpstream.ProjectiveTateLefschetzPolarization
import MumfordUpstream.PureTateInteriorDetection

/-! A nonnegative form on the primitive odd compact-support extension
is enough for the projective restriction quotient to be Tate. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open Mumford (rationalOddPart oddRestrictionQuotient)
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive
  fourfold_openRestriction_stableHodgeKernel rationallyConnected_fourfold_extremeHodgePiece_eq_bot)
open MumfordUpstream.PureHodgeTransport MumfordUpstream.ProjectiveBettiPure
open MumfordUpstream.InteriorAnnihilatorComplexification
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H₄ (W : Variety) := projectiveBettiPure W 4 (by decide)
private abbrev B (W : Variety) (hW : W.complexDimension = 4) :
    LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])

private theorem stable_projectors_oddPartRange {V : Type*} [AddCommGroup V] [Module ℚ V]
    (H : Pure V 4) (E : Submodule ℚ V) (s : Module.End ℚ V)
    (hE : ∀ i x, x ∈ (E.subtype.baseChange ℂ).range →
      pureProjector H i x ∈ (E.subtype.baseChange ℂ).range)
    (hS : ∀ (i : ℕ × ℕ) x, x ∈ H.piece i.1 i.2 → s.baseChange ℂ x ∈ H.piece i.1 i.2) :
    let e := (rationalOddPart s).comp E.subtype
    ∀ i x, x ∈ (e.baseChange ℂ).range → pureProjector H i x ∈ (e.baseChange ℂ).range := by
  intro e i x
  rintro ⟨a,rfl⟩
  let p := rationalOddPart s
  have hP : ∀ j : ℕ × ℕ, (H.piece j.1 j.2).map (p.baseChange ℂ) ≤ H.piece j.1 j.2 := by
    rintro j _ ⟨z,hz,rfl⟩
    have he : p.baseChange ℂ z = (2 : ℚ)⁻¹ • (z - s.baseChange ℂ z) := by
      simp only [p,rationalOddPart, LinearMap.baseChange_smul,LinearMap.smul_apply,
        LinearMap.baseChange_sub,LinearMap.sub_apply,LinearMap.baseChange_id,LinearMap.id_apply]
    rw [he]
    exact Submodule.smul_of_tower_mem _ (2⁻¹ : ℚ)
      ((H.piece j.1 j.2).sub_mem hz (hS j z hz))
  obtain ⟨b,hb⟩ := hE i _ (LinearMap.mem_range_self (E.subtype.baseChange ℂ) a)
  refine ⟨b, ?_⟩
  change (p.comp E.subtype).baseChange ℂ b =
    pureProjector H i ((p.comp E.subtype).baseChange ℂ a)
  rw [LinearMap.baseChange_comp,LinearMap.comp_apply,LinearMap.comp_apply,hb,
    pureProjector_commutes_of_mapsPieces H _ hP]

private theorem interiorRange_middle_of_primitive_nonnegative {V T : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup T] [Module ℚ T]
    (H : Pure V 4) (F : Submodule ℂ (ℂ ⊗[ℚ] V)) (M : V →ₗ[ℚ] T)
    (hF : ∀ i x, x ∈ F → pureProjector H i x ∈ F)
    (hConj : ∀ x, x ∈ F → conjugate V x ∈ F)
    (hTop : H.piece 4 0 = ⊥) (hBottom : H.piece 0 4 = ⊥)
    (hPrim : ∀ x ∈ H.piece 3 1, M.baseChange ℂ x = 0)
    (C : LinearMap.BilinForm ℚ V)
    (hNeg : ∀ x ∈ H.piece 3 1, x ≠ 0 → (C.baseChange ℂ (conjugate V x) x).re < 0)
    (hNonneg : ∀ x ∈ F, M.baseChange ℂ x = 0 → 0 ≤ (C.baseChange ℂ (conjugate V x) x).re) :
    F ≤ H.piece 2 2 := by
  have h31 : ∀ x ∈ H.piece 3 1, x ∈ F → x = 0 := by
    intro x hp hf
    by_contra hne
    exact (not_lt_of_ge (hNonneg x hf (hPrim x hp))) (hNeg x hp hne)
  have hOther (i : ℕ × ℕ) (hi : i ≠ (2,2)) (x : ℂ ⊗[ℚ] V)
      (hx : x ∈ H.piece i.1 i.2) (hfx : x ∈ F) : x = 0 := by
    obtain ⟨p,q⟩ := i
    by_cases hh : p+q=4
    · have hCases : (p,q) = (4,0) ∨ (p,q) = (0,4) ∨ (p,q) = (3,1) ∨ (p,q) = (1,3) := by
        have hneq : ¬(p=2 ∧ q=2) := fun h => hi (Prod.ext h.1 h.2)
        simp only [Prod.mk.injEq]
        omega
      rcases hCases with h | h | h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        rwa [hTop,Submodule.mem_bot] at hx
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        rwa [hBottom,Submodule.mem_bot] at hx
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact h31 x hx hfx
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        have h₀ := h31 (conjugate V x) ((H.conjugate_mem_iff 3 1 x).mpr hx) (hConj x hfx)
        have he := congrArg (conjugate V) h₀
        rwa [conjugate_conjugate,map_zero] at he
    · rwa [H.piece_eq_bot_of_add_ne p q hh,Submodule.mem_bot] at hx
  intro x hx
  have hM : x - pureProjector H (2,2) x = 0 := by
    apply eq_zero_of_pureProjectors H
    intro i
    rw [map_sub]
    by_cases hi : i = (2,2)
    · subst i
      rw [pureProjector_apply_of_mem H _ (pureProjector_mem H _ x),sub_self]
    · rw [pureProjector_apply_of_mem_ne H (pureProjector_mem H _ x) (Ne.symm hi),sub_zero]
      exact hOther i hi _ (pureProjector_mem H i x) (hF i x hx)
  rw [sub_eq_zero.mp hM]
  exact pureProjector_mem H (2,2) x

/-- The ambient primitive test gives Tate type of the entire odd
restriction quotient of the marked regular open. -/
theorem projectiveOddRestrictionTate_of_primitive_nonnegative
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (W : Variety)
    (hW : W.complexDimension = 4) (hRC : RationallyConnected W)
    {U : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (u : U ⟶ W.toOver) [Nonempty U.left] [IsOpenImmersion u.left]
    (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 W.toOver)
    (c : W.rationalCohomology 2) (hTateTwo : W.rationalHodgeClasses 1 = ⊤)
    (P : PurePolarization (H₄ W))
    (hOff : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ (H₄ W).piece i.1 i.2, x ≠ 0 →
      (B W hW).baseChange ℂ x (conjugate (W.rationalCohomology 4) x) ≠ 0)
    (C : LinearMap.BilinForm ℚ (W.rationalCohomology 4))
    (hNeg : ∀ x ∈ (H₄ W).piece 3 1, x ≠ 0 → (C.baseChange ℂ (conjugate _ x) x).re < 0)
    (hNonneg : let e := (rationalOddPart (schemeBettiMap Q 4 d).hom).comp (openInteriorSubspace W u).subtype
      ∀ x ∈ (e.baseChange ℂ).range, (rationalLefschetzCup W c 4).baseChange ℂ x = 0 →
        0 ≤ (C.baseChange ℂ (conjugate _ x) x).re) :
    (W.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 d).hom
      (schemeBettiMap Q 4 u).hom) = ⊤ := by
  let s := (schemeBettiMap Q 4 d).hom
  let r := (schemeBettiMap Q 4 u).hom
  let F := oddRestrictionQuotient s r
  let E := openInteriorSubspace W u
  let e := (rationalOddPart s).comp E.subtype
  let V := W.rationalCohomology 4
  let : FiniteDimensional ℚ V := integralProjective_cohomology_finite W 4
  have hFor : Function.Surjective F := by
    rintro ⟨x,a,ha⟩
    exact ⟨a,Subtype.ext ha⟩
  have hSign (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) (hx : x ∈ (H₄ W).piece i.1 i.2) :
      s.baseChange ℂ x ∈ (H₄ W).piece i.1 i.2 :=
    projectiveBettiPure_pullback_piece d 4 (by decide) i.1 i.2 x hx
  have hF := stable_projectors_oddPartRange (H₄ W) E s (projectiveOpenInterior_hodgeStable loc W hW u) hSign
  have hConj (x : ℂ ⊗[ℚ] V) (hx : x ∈ (e.baseChange ℂ).range) :
      conjugate V x ∈ (e.baseChange ℂ).range := by
    obtain ⟨a,rfl⟩ := hx
    exact ⟨conjugate E a,baseChange_conjugate e a⟩
  have hPrim := (projectiveFourfold_tateLefschetzCups W hW hTateTwo c).2 (3,1) (by decide)
  have hMiddle := interiorRange_middle_of_primitive_nonnegative (H₄ W) (e.baseChange ℂ).range
    (rationalLefschetzCup W c 4) hF hConj
    (rationallyConnected_fourfold_extremeHodgePiece_eq_bot W hW hRC (4,0) (Or.inr rfl))
    (rationallyConnected_fourfold_extremeHodgePiece_eq_bot W hW hRC (0,4) (Or.inl rfl)) hPrim C hNeg hNonneg
  obtain ⟨hSym,hND⟩ := projectiveMiddlePairing_symmetric_nondegenerate W hW
  obtain ⟨hAnn,hDual⟩ := oddRestriction_complex_annihilators _ hSym hND E s r
    (projectiveMiddlePairing_involution_adjoint W hW d hd)
    (projectiveOpenInteriorExtension_orthogonal W u hW)
  have hK := stableKernel_oddRestrictionQuotient (H₄ W) s r
    (fun i x hx => hSign i x hx) (fourfold_openRestriction_stableHodgeKernel loc W hW u)
  have hLift (a : E) : ∃ z ∈ (H₄ W).hodgeClasses 2, F z = F (e a) := by
    refine ⟨e a, ?_, rfl⟩
    change (1 : ℂ) ⊗ₜ[ℚ] e a ∈ (H₄ W).piece 2 2
    exact hMiddle ⟨(1 : ℂ) ⊗ₜ[ℚ] a,LinearMap.baseChange_tmul e 1 a⟩
  rw [← projectiveBettiPure_hodgeClasses_two W]
  exact map_hodgeClasses_eq_top_of_interiorTests (H₄ W) P F e hFor _ hAnn hDual
    (projectiveMiddlePairing_projector_adjoint W hW) hOff hK hLift

/-- The primitive portion of the odd interior is nonnegative whenever
the odd restriction quotient is Tate. This uses the actual annihilator
of the restriction kernel, including the boundary radical. -/
theorem projectivePrimitiveInterior_nonnegative_of_oddRestrictionTate
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (W : Variety)
    (hW : W.complexDimension = 4)
    {U : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (u : U ⟶ W.toOver) [Nonempty U.left] [IsOpenImmersion u.left]
    (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 W.toOver)
    (c : W.rationalCohomology 2) (P : PurePolarization (H₄ W))
    (hOff : ∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ (H₄ W).piece i.1 i.2, x ≠ 0 →
      (B W hW).baseChange ℂ x (conjugate (W.rationalCohomology 4) x) ≠ 0)
    (C : LinearMap.BilinForm ℚ (W.rationalCohomology 4))
    (hPos : ∀ x ∈ (H₄ W).piece 2 2, (rationalLefschetzCup W c 4).baseChange ℂ x = 0 →
      0 ≤ (C.baseChange ℂ (conjugate _ x) x).re)
    (hTate : (W.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 d).hom
      (schemeBettiMap Q 4 u).hom) = ⊤) :
    let e := (rationalOddPart (schemeBettiMap Q 4 d).hom).comp (openInteriorSubspace W u).subtype
    ∀ x ∈ (e.baseChange ℂ).range, (rationalLefschetzCup W c 4).baseChange ℂ x = 0 →
      0 ≤ (C.baseChange ℂ (conjugate _ x) x).re := by
  let s := (schemeBettiMap Q 4 d).hom
  let r := (schemeBettiMap Q 4 u).hom
  let F := oddRestrictionQuotient s r
  let E := openInteriorSubspace W u
  let e := (rationalOddPart s).comp E.subtype
  let V := W.rationalCohomology 4
  let : FiniteDimensional ℚ V := integralProjective_cohomology_finite W 4
  have hFor : Function.Surjective F := by
    rintro ⟨x,a,ha⟩
    exact ⟨a,Subtype.ext ha⟩
  have hSign (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) (hx : x ∈ (H₄ W).piece i.1 i.2) :
      s.baseChange ℂ x ∈ (H₄ W).piece i.1 i.2 :=
    projectiveBettiPure_pullback_piece d 4 (by decide) i.1 i.2 x hx
  obtain ⟨hSym,hND⟩ := projectiveMiddlePairing_symmetric_nondegenerate W hW
  obtain ⟨hAnn,hDual⟩ := oddRestriction_complex_annihilators _ hSym hND E s r
    (projectiveMiddlePairing_involution_adjoint W hW d hd)
    (projectiveOpenInteriorExtension_orthogonal W u hW)
  have hK := stableKernel_oddRestrictionQuotient (H₄ W) s r
    (fun i x hx => hSign i x hx) (fourfold_openRestriction_stableHodgeKernel loc W hW u)
  rw [← projectiveBettiPure_hodgeClasses_two W] at hTate
  have hMiddle : (e.baseChange ℂ).range ≤ (H₄ W).piece 2 2 :=
    pureTateQuotient_interior_middle (H₄ W) P F e hFor _ hAnn hDual
      (projectiveMiddlePairing_projector_adjoint W hW) hOff hK hTate
  exact fun x hx hp => hPos x (hMiddle hx) hp

#print axioms projectiveOddRestrictionTate_of_primitive_nonnegative
#print axioms projectivePrimitiveInterior_nonnegative_of_oddRestrictionTate

end
end Mumford.Betti
