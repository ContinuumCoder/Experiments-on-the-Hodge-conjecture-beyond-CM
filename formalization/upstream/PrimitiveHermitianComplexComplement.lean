import MumfordUpstream.PrimitiveHermitianOrthogonalComplement
import Mathlib.Analysis.Complex.Basic

/-! Positive and negative dimensions descend through the removal of a
hyperbolic plane. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hermitianSquareReal (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

local notation "squareRe" => hermitianSquareReal

def complexHermitianHyperbolicBlock : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

local notation "J" => complexHermitianHyperbolicBlock

theorem hermitianSquareReal_congruence (A U : Matrix ι ι ℂ) (x : ι → ℂ) :
    squareRe (Uᴴ*A*U) x = squareRe A (U *ᵥ x) := by
  unfold hermitianSquareReal
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]

theorem hermitianSquareReal_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    squareRe (Matrix.reindex e e A) (x ∘ e.symm) = squareRe A x := by
  unfold hermitianSquareReal
  apply congrArg Complex.re
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Matrix.reindex_apply,Matrix.submatrix_apply,
    Function.comp_apply]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]

theorem signed_definite_subspace_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) (s : ℝ) (W : Submodule ℂ (ι → ℂ))
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < s * squareRe A x) :
    ∃ V : Submodule ℂ (κ → ℂ), Module.finrank ℂ V = Module.finrank ℂ W ∧
      ∀ x ∈ V, x ≠ 0 → 0 < s * squareRe (Matrix.reindex e e A) x := by
  let f := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  refine ⟨W.map f.toLinearMap,f.finrank_map_eq _,?_⟩
  rintro _ ⟨x,hx,rfl⟩ hne
  change f x ≠ 0 at hne
  change 0 < s * squareRe (Matrix.reindex e e A) (x ∘ e.symm)
  rw [hermitianSquareReal_reindex]
  exact hW x hx (fun h => hne (by rw [h,map_zero]))

private theorem hyperbolicBlock_squareRe (B : Matrix ι ι ℂ) (x : Fin 2 ⊕ ι → ℂ) :
    squareRe (Matrix.fromBlocks J 0 0 B) x =
      squareRe J (x ∘ Sum.inl) + squareRe B (x ∘ Sum.inr) := by
  unfold hermitianSquareReal
  simp only [dotProduct,Complex.add_re,Matrix.mulVec,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Fintype.sum_sum_type,Pi.star_apply,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,zero_add,
    Function.comp_apply]

private theorem plane_on_kernel_squareRe (s : ℝ) (hs : s = 1 ∨ s = -1) (a : Fin 2 → ℂ)
    (ha : a 0 + (s : ℂ) * a 1 = 0) : s * squareRe J a ≤ 0 := by
  have h0 : a 0 = -(s : ℂ) * a 1 := by linear_combination ha
  have he : star (a 1) * a 1 = (Complex.normSq (a 1) : ℂ) :=
    (mul_comm _ _).trans (Complex.mul_conj _)
  unfold hermitianSquareReal
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Fin.sum_univ_two]
  change s * (star (a 0) * (0 * a 0 + 1 * a 1) + star (a 1) * (1 * a 0 + 0 * a 1)).re ≤ 0
  simp only [zero_mul,one_mul,zero_add,add_zero]
  rcases hs with rfl|rfl
  · simp only [Complex.ofReal_one,neg_one_mul] at h0
    rw [h0,star_neg,neg_mul,mul_neg,he,← neg_add,Complex.neg_re,Complex.add_re,Complex.ofReal_re,one_mul]
    linarith [Complex.normSq_nonneg (a 1)]
  · simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_neg,one_mul] at h0
    rw [h0,he,Complex.add_re,Complex.ofReal_re,neg_one_mul]
    linarith [Complex.normSq_nonneg (a 1)]

/-- A subspace definite for a prescribed sign descends through one
orthogonal hyperbolic plane, with a dimension loss of at most one. -/
theorem signed_definite_subspace_of_complex_plane_complement (B : Matrix ι ι ℂ)
    (A U : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℂ) (hU : U.det ≠ 0)
    (hAB : Uᴴ*A*U = Matrix.fromBlocks J 0 0 B)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (W : Submodule ℂ (Fin 2 ⊕ ι → ℂ))
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < s * squareRe A x) :
    ∃ V : Submodule ℂ (ι → ℂ), Module.finrank ℂ W ≤ Module.finrank ℂ V + 1 ∧
      ∀ x ∈ V, x ≠ 0 → 0 < s * squareRe B x := by
  have hUnit := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU)
  let F := U.mulVecLin
  have hFi : Function.Injective F := Matrix.mulVec_injective_iff_isUnit.mpr hUnit
  have hFs : Function.Surjective F := Matrix.mulVec_surjective_iff_isUnit.mpr hUnit
  let W' := W.comap F
  have hDim : Module.finrank ℂ W' = Module.finrank ℂ W := by
    have he := (Submodule.equivMapOfInjective F hFi W').finrank_eq
    rw [Submodule.map_comap_eq_of_surjective hFs W] at he
    exact he
  let ℓ : W' →ₗ[ℂ] ℂ := ((LinearMap.proj (Sum.inl 0) + (s : ℂ) • LinearMap.proj (Sum.inl 1)) :
    (Fin 2 ⊕ ι → ℂ) →ₗ[ℂ] ℂ).comp W'.subtype
  let Z := ℓ.ker
  have hZ : Module.finrank ℂ W' ≤ Module.finrank ℂ Z + 1 := by
    have h := ℓ.finrank_range_add_finrank_ker
    have hr : Module.finrank ℂ ℓ.range ≤ 1 := by
      simpa using ℓ.range.finrank_le
    change Module.finrank ℂ ℓ.range + Module.finrank ℂ Z = _ at h
    omega
  let G : Z →ₗ[ℂ] (ι → ℂ) := LinearMap.pi (fun i =>
    (LinearMap.proj (Sum.inr i)).comp (W'.subtype.comp Z.subtype))
  have hG (u : Z) (hu : u ≠ 0) : 0 < s * squareRe B (G u) := by
    let x := u.val.val
    have hnx : x ≠ 0 := fun hz => hu (Subtype.ext (Subtype.ext hz))
    have hz : (x ∘ Sum.inl) 0 + (s : ℂ) * (x ∘ Sum.inl) 1 = 0 := u.property
    have hPlane := plane_on_kernel_squareRe s hs (x ∘ Sum.inl) hz
    have h := hW (F x) u.val.property (fun hz => hnx (hFi (hz.trans (map_zero F).symm)))
    change 0 < s * squareRe A (U *ᵥ x) at h
    rw [← hermitianSquareReal_congruence,hAB,hyperbolicBlock_squareRe,mul_add] at h
    change 0 < s * squareRe B (x ∘ Sum.inr)
    linarith
  have hGi : Function.Injective G := by
    intro x y hxy
    let t : Z := x-y
    have htG : G t = 0 := by
      funext i
      change x.val.val (Sum.inr i) - y.val.val (Sum.inr i) = 0
      exact sub_eq_zero.mpr (congrFun hxy i)
    have ht : t = 0 := by
      by_contra hn
      have h := hG t hn
      rw [htG] at h
      simp [hermitianSquareReal] at h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have h := congrArg (fun v : Z => v.val.val i) ht
    exact sub_eq_zero.mp h
  refine ⟨G.range,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hGi,← hDim]
    exact hZ
  · rintro x ⟨u,rfl⟩ hx
    exact hG u (fun hu => hx (by rw [hu,map_zero]))

/-- A split complex form has definite subspaces of either sign, each
with dimension equal to the number of hyperbolic pairs. -/
theorem signed_definite_subspace_of_complex_split
    (A T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hT : T.det ≠ 0)
    (hAT : Tᴴ*A*T = Matrix.fromBlocks 0 1 1 0)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ W : Submodule ℂ (ι ⊕ ι → ℂ), Module.finrank ℂ W = Fintype.card ι ∧
      ∀ x ∈ W, x ≠ 0 → 0 < s * squareRe A x := by
  let S : (ι → ℂ) →ₗ[ℂ] (ι ⊕ ι → ℂ) :=
    { toFun := fun x => Sum.elim x ((s : ℂ) • x)
      map_add' := by intro x y; funext i; cases i <;> simp [smul_add]
      map_smul' := by
        intro a x
        funext i
        cases i <;> simp [smul_smul,mul_comm] <;> ring }
  have hSi : Function.Injective S := fun x y h => funext fun i => congrFun h (Sum.inl i)
  have hUnit := (Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hT)
  let F := T.mulVecLin.comp S
  have hFi : Function.Injective F := (Matrix.mulVec_injective_iff_isUnit.mpr hUnit).comp hSi
  refine ⟨F.range,?_ ,?_⟩
  · rw [LinearMap.finrank_range_of_inj hFi]
    simp
  · rintro _ ⟨x,rfl⟩ hx
    have hne : x ≠ 0 := fun he => hx (by rw [he,map_zero])
    have hGram : squareRe A (F x) = squareRe (Matrix.fromBlocks 0 1 1 0) (S x) := by
      change squareRe A (T *ᵥ S x) = _
      rw [← hermitianSquareReal_congruence,hAT]
    have hNorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := (mul_comm _ _).trans (Complex.mul_conj z)
    have hSwitch :
        Matrix.fromBlocks (0 : Matrix ι ι ℂ) 1 1 0 *ᵥ S x = Sum.elim ((s : ℂ) • x) x := by
      change Matrix.fromBlocks _ _ _ _ *ᵥ Sum.elim x ((s : ℂ) • x) = _
      funext i
      cases i <;> simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
    have hSq : squareRe (Matrix.fromBlocks 0 1 1 0) (S x) =
        s * (2 * ∑ i, Complex.normSq (x i)) := by
      unfold hermitianSquareReal
      rw [hSwitch]
      change (star (Sum.elim x ((s : ℂ) • x)) ⬝ᵥ Sum.elim ((s : ℂ) • x) x).re = _
      have key (z : ℂ) : star z * ((s : ℂ) * z) = (s : ℂ) * (Complex.normSq z : ℂ) := by
        rw [← hNorm]
        ring
      simp only [dotProduct,Fintype.sum_sum_type,Pi.star_apply,Sum.elim_inl,Sum.elim_inr,
        Pi.smul_apply,smul_eq_mul,star_mul,show ∀ r : ℝ, star (r : ℂ) = r from Complex.conj_ofReal,
        key,mul_assoc]
      simp only [← Finset.mul_sum,← Complex.ofReal_sum,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    have hSum : 0 < ∑ i, Complex.normSq (x i) := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
    rw [hGram,hSq]
    rcases hs with rfl|rfl <;> simp <;> linarith

#print axioms signed_definite_subspace_of_complex_plane_complement
#print axioms signed_definite_subspace_of_complex_split
#print axioms signed_definite_subspace_reindex

end

end MumfordUpstream.CyclicPeriodCompactCurve
