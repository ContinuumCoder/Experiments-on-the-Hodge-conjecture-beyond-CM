import MumfordUpstream.WeightOneFaithfulness
import OAI.AlgebraicGeometry.ComplexMultiplication.RationalGroupEndomorphisms
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.IntrinsicWeight
import OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.ProjectiveGraph
import OAI.AlgebraicGeometry.Albanese.Construction.Mon
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-! Rational endomorphism actions on genuine abelian varieties.
The Betti action is contravariant, so it takes values in the opposite of
the ring of linear endomorphisms. This order is then accounted for by the
commutativity of the source field.
-/

namespace Mumford

open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open scoped CategoryTheory.MonObj TensorProduct nonZeroDivisors

noncomputable section

abbrev GroupEnd (A : AbelianVariety) := GroupEndomorphismRing.GroupEndomorphism A.toOver

abbrev RationalGroupEnd (A : AbelianVariety) :=
  RationalGroupEndomorphisms.RationalGroupEndomorphism A.toOver

abbrev H1End (A : AbelianVariety) := Module.End ℚ (A.variety.rationalCohomology 1)

/-- Actual algebraic endomorphisms act contravariantly on rational Betti `H¹`. -/
def groupEndH1 (A : AbelianVariety) : GroupEnd A →+* (H1End A)ᵐᵒᵖ where
  toFun f := .op (AbelianVariety.h1Pullback (GroupEndomorphismRing.GroupEndomorphism.toHom A.toOver f))
  map_zero' := by
    apply MulOpposite.unop_injective
    exact (h1Pullback_pointwisePow (𝟙 A.toOver) 0).trans (zero_nsmul _)
  map_one' := by
    apply MulOpposite.unop_injective
    exact h1Pullback_id A
  map_add' f g := by
    apply MulOpposite.unop_injective
    exact h1Pullback_pointwiseMul (GroupEndomorphismRing.GroupEndomorphism.toHom A.toOver f)
      (GroupEndomorphismRing.GroupEndomorphism.toHom A.toOver g)
  map_mul' f g := by
    apply MulOpposite.unop_injective
    exact h1Pullback_comp (GroupEndomorphismRing.GroupEndomorphism.toHom A.toOver g)
      (GroupEndomorphismRing.GroupEndomorphism.toHom A.toOver f)

theorem groupEndH1_injective (A : AbelianVariety) : Function.Injective (groupEndH1 A) := by
  intro f g h
  exact congrArg Additive.ofMul (Grp.hom_ext _ _
    (h1Pullback_faithful _ _ (congrArg MulOpposite.unop h)))

/-- Betti realization of the rational endomorphism algebra of the abelian variety. -/
def rationalGroupEndH1 (A : AbelianVariety) : RationalGroupEnd A →ₐ[ℚ] (H1End A)ᵐᵒᵖ :=
  AlgHom.liftEquiv ℤ ℚ (GroupEnd A) (H1End A)ᵐᵒᵖ (groupEndH1 A).toIntAlgHom

@[simp] theorem rationalGroupEndH1_tmul (A : AbelianVariety) (q : ℚ) (f : GroupEnd A) :
    rationalGroupEndH1 A (q ⊗ₜ[ℤ] f) = q • groupEndH1 A f := rfl

private theorem injective_rationalization {R S : Type} [Ring R] [Ring S] [Algebra ℚ S]
    (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (AlgHom.liftEquiv ℤ ℚ R S f.toIntAlgHom) := by
  let F := AlgHom.liftEquiv ℤ ℚ R S f.toIntAlgHom
  apply (injective_iff_map_eq_zero F).mpr
  intro x hx
  obtain ⟨⟨r, s⟩, hsr⟩ := IsLocalizedModule.surj ℤ⁰ (TensorProduct.mk ℤ ℚ R 1) x
  change (s : ℤ) • x = 1 ⊗ₜ[ℤ] r at hsr
  have hr : r = 0 := by
    apply hf
    have hz := congrArg F hsr
    have hF : F (1 ⊗ₜ[ℤ] r) = f r := by simp [F]
    rw [map_zsmul, hx, smul_zero, hF] at hz
    exact hz.symm.trans f.map_zero.symm
  have hzero : (s : ℤ) • x = 0 := by simpa only [hr, TensorProduct.tmul_zero] using hsr
  have hs : (s : ℤ) ≠ 0 := nonZeroDivisors.ne_zero s.property
  rw [← Int.cast_smul_eq_zsmul ℚ] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left (Int.cast_ne_zero.mpr hs)

/-- Passing to rational endomorphisms preserves faithfulness. -/
theorem rationalGroupEndH1_injective (A : AbelianVariety) : Function.Injective (rationalGroupEndH1 A) :=
  injective_rationalization (groupEndH1 A) (groupEndH1_injective A)

private theorem geometricAlbaneseH1 : Transport.Constructions.HodgeComparisonInput := by
  intro X x₀ A a ha
  obtain ⟨HA, HX, e, hA, hX, he, hh, hi⟩ :=
    Albanese.HodgeComparisonIs.CM.Construction.albanese_h1_hodge_iso X x₀ A a ha
  exact ⟨HA, HX, e, hA, hX, he, hh, hi⟩

/-- A type-preserving rational endomorphism of `H¹` is realized by an actual
rational algebraic endomorphism, using algebraization after clearing denominators. -/
theorem hodgeEnd_mem_rationalGroupEndH1_range (A : AbelianVariety) (u : H1End A)
    (h10 : ∀ x ∈ A.h1Holomorphic, u.baseChange ℂ x ∈ A.h1Holomorphic)
    (h01 : ∀ x ∈ A.h1Antiholomorphic, u.baseChange ℂ x ∈ A.h1Antiholomorphic) :
    MulOpposite.op u ∈ (rationalGroupEndH1 A).range := by
  obtain ⟨m, hm, f, hf, huf⟩ := IntrinsicWeight.Constructions.weight_one_algebraicity
    ComplexGroups.HolomorphicAlgebraicity.ProjectiveGraph.CM.holomorphic_group_hom_is_algebraic
    Albanese.Construction.Mon.exists_albanese geometricAlbaneseH1 A A u h10 h01
  let _ := hf
  let g : GroupEnd A := Additive.ofMul (Grp.homMk f)
  refine ⟨(m : ℚ)⁻¹ ⊗ₜ[ℤ] g, ?_⟩
  change rationalGroupEndH1 A ((m : ℚ)⁻¹ ⊗ₜ[ℤ] g) = MulOpposite.op u
  rw [rationalGroupEndH1_tmul A]
  apply MulOpposite.unop_injective
  change (m : ℚ)⁻¹ • AbelianVariety.h1Pullback f = u
  rw [huf, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]

/-- A rational field action of Hodge endomorphisms is induced by a unique
action of that field on the abelian variety up to isogeny. -/
theorem algebraizeRationalFieldAction (A : AbelianVariety) {E : Type} [Field E] [Algebra ℚ E]
    (ρ : E →ₐ[ℚ] H1End A)
    (h10 : ∀ a x, x ∈ A.h1Holomorphic → (ρ a).baseChange ℂ x ∈ A.h1Holomorphic)
    (h01 : ∀ a x, x ∈ A.h1Antiholomorphic → (ρ a).baseChange ℂ x ∈ A.h1Antiholomorphic) :
    ∃! e : E →ₐ[ℚ] RationalGroupEnd A, ∀ a, rationalGroupEndH1 A (e a) = MulOpposite.op (ρ a) := by
  let ρop : E →ₐ[ℚ] (H1End A)ᵐᵒᵖ :=
    { toFun a := .op (ρ a)
      map_one' := congrArg MulOpposite.op ρ.map_one
      map_zero' := congrArg MulOpposite.op ρ.map_zero
      map_add' a b := congrArg MulOpposite.op (ρ.map_add a b)
      map_mul' a b := congrArg MulOpposite.op ((congrArg ρ (mul_comm a b)).trans (ρ.map_mul b a))
      commutes' q := congrArg MulOpposite.op (ρ.commutes q) }
  let e := AlgEquiv.ofInjective (rationalGroupEndH1 A) (rationalGroupEndH1_injective A)
  let r := ρop.codRestrict (rationalGroupEndH1 A).range
    (fun a => hodgeEnd_mem_rationalGroupEndH1_range A (ρ a) (h10 a) (h01 a))
  refine ⟨e.symm.toAlgHom.comp r, ?_, ?_⟩
  · intro a
    exact congrArg Subtype.val (e.apply_symm_apply (r a))
  · intro other h
    ext a
    apply rationalGroupEndH1_injective A
    exact (h a).trans (congrArg Subtype.val (e.apply_symm_apply (r a))).symm

#print axioms rationalGroupEndH1_injective
#print axioms algebraizeRationalFieldAction

end

end Mumford
