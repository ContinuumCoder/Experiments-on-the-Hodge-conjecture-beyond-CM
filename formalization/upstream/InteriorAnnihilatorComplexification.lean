import Mumford.DualCoefficientExtension
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! A rational compact-support annihilator identity remains exact after
complexification, even when the ordinary cohomology of the open has not
been shown finite-dimensional. -/

namespace MumfordUpstream.InteriorAnnihilatorComplexification

open scoped TensorProduct
open Mumford.DualCoefficientExtension

noncomputable section

variable {F A W Z : Type*} [Field F]
  [AddCommGroup A] [Module F A] [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]

/-- Over a field, an inclusion of kernels gives a linear factorization on
the whole target, by extending the factor from the range. -/
private theorem factors_of_ker_le (r : A →ₗ[F] W) (q : A →ₗ[F] Z)
    (h : r.ker ≤ q.ker) : ∃ s : W →ₗ[F] Z, q = s.comp r := by
  obtain ⟨π,hπ⟩ := r.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let e := r.quotKerEquivRange
  let t := r.ker.liftQ q h
  refine ⟨(t.comp e.symm.toLinearMap).comp π,?_⟩
  apply LinearMap.ext
  intro a
  let x : r.range := ⟨r a,⟨a,rfl⟩⟩
  have hπa : π (r a) = x := LinearMap.congr_fun hπ x
  change q a = t (e.symm (π (r a)))
  rw [hπa]
  exact ((congrArg t (r.quotKerEquivRange_symm_apply_image a x.property)).trans
    (Submodule.liftQ_apply _ _ _)).symm

variable (K : Type*) [Field K] [Algebra F K]

private theorem baseChange_ker_eq_of_ker_eq (r : A →ₗ[F] W) (q : A →ₗ[F] Z)
    (h : r.ker = q.ker) (a : K ⊗[F] A) :
    r.baseChange K a = 0 ↔ q.baseChange K a = 0 := by
  obtain ⟨s,hs⟩ := factors_of_ker_le r q h.le
  obtain ⟨t,ht⟩ := factors_of_ker_le q r h.ge
  have h₁ : q.baseChange K = (s.baseChange K).comp (r.baseChange K) := by
    rw [← LinearMap.baseChange_comp,← hs]
  have h₂ : r.baseChange K = (t.baseChange K).comp (q.baseChange K) := by
    rw [← LinearMap.baseChange_comp,← ht]
  exact ⟨fun ha => by rw [h₁,LinearMap.comp_apply,ha,map_zero],
    fun ha => by rw [h₂,LinearMap.comp_apply,ha,map_zero]⟩

variable {L R : Type*} [AddCommGroup L] [Module ℚ L] [AddCommGroup R] [Module ℚ R]
  {E : Type*} [Field E] [Algebra ℚ E]

theorem baseChange_restrict_eq_zero_iff_annihilator
    (B : LinearMap.BilinForm ℚ L) (V : Submodule ℚ L) (r : L →ₗ[ℚ] R)
    (h : ∀ a : L, r a = 0 ↔ ∀ v ∈ V, B a v = 0) (a : E ⊗[ℚ] L) :
    r.baseChange E a = 0 ↔
      ∀ v ∈ (V.subtype.baseChange E).range, B.baseChange E a v = 0 := by
  let p : L →ₗ[ℚ] Module.Dual ℚ V := (LinearMap.lcomp ℚ ℚ V.subtype).comp B
  have hk : r.ker = p.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,h x]
    constructor
    · intro hx
      apply LinearMap.ext
      exact fun v => hx v v.property
    · intro hx v hv
      exact LinearMap.congr_fun hx ⟨v,hv⟩
  let C := B.baseChange E
  let D := dualCoefficientMap (K := E) (V := V)
  have hD (a : E ⊗[ℚ] L) (v : E ⊗[ℚ] V) :
      D (p.baseChange E a) v = C a (V.subtype.baseChange E v) := by
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | tmul s x =>
      induction v using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add,ha,hb]
      | tmul t v =>
        rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,dualCoefficientMap_tmul]
        change s * (t * algebraMap ℚ E (B x v)) = B.baseChange E (s ⊗ₜ[ℚ] x) (t ⊗ₜ[ℚ] (v : L))
        rw [LinearMap.BilinForm.baseChange_tmul,Algebra.smul_def]
        ring
  rw [baseChange_ker_eq_of_ker_eq E r p hk]
  constructor
  · rintro ha _ ⟨v,rfl⟩
    rw [← hD,ha,map_zero,LinearMap.zero_apply]
  · intro ha
    apply (dualCoefficientMap_injective (K := E) (V := V))
    apply LinearMap.ext
    intro v
    rw [hD,map_zero,LinearMap.zero_apply]
    exact ha _ ⟨v,rfl⟩

#print axioms baseChange_restrict_eq_zero_iff_annihilator

end
end MumfordUpstream.InteriorAnnihilatorComplexification
