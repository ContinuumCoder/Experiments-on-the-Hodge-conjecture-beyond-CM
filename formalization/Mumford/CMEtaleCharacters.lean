import Mumford.CMFromCommonConjugation
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Complex conjugation on the factors of an étale algebra -/

namespace Mumford.CMEtaleCharacters

open NumberField ComplexEmbedding Mumford.CMFromCommonConjugation

noncomputable section

variable {E ω : Type*} [CommRing E] [Algebra ℚ E]

/-- Stability of a faithful coordinate algebra under ordinary complex
conjugation determines a rational algebra involution. -/
theorem exists_coefficientConjugation (η : E →ₐ[ℚ] (ω → ℂ)) (hi : Function.Injective η)
    (h : ∀ a : E, ∃ b : E, ∀ w, η b w = star (η a w)) :
    ∃ σ : E ≃ₐ[ℚ] E, ∀ a w, η (σ a) w = star (η a w) := by
  choose s hs using h
  have hinv (a : E) : s (s a) = a := by
    apply hi
    funext w
    rw [hs, hs, star_star]
  refine ⟨{ toFun := s, invFun := s, left_inv := hinv, right_inv := hinv
            map_add' := ?_, map_mul' := ?_, commutes' := ?_ }, hs⟩
  · intro a b
    apply hi
    funext w
    simp [hs]
  · intro a b
    apply hi
    funext w
    simp [hs]
  · intro q
    apply hi
    funext w
    rw [hs, η.commutes]
    change star (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q
    simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → Type*)
  [∀ i, Field (K i)] [∀ i, NumberField (K i)]

private def projection (i : ι) : (∀ j, K j) →ₐ[ℚ] K i where
  toFun a := a i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def idem (i : ι) : ∀ j, K j := Pi.single i 1

omit [Fintype ι] [∀ i, NumberField (K i)] in
private theorem idem_mul (i : ι) (a : ∀ j, K j) : idem K i * a = Pi.single i (a i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [idem]
  · simp [idem, Pi.single_eq_of_ne h]

omit [Fintype ι] in
private theorem idem_fixed (η : (∀ j, K j) →ₐ[ℚ] (ω → ℂ)) (hi : Function.Injective η)
    (σ : (∀ j, K j) ≃ₐ[ℚ] (∀ j, K j)) (hσ : ∀ a w, η (σ a) w = star (η a w)) (i : ι) : σ (idem K i) = idem K i := by
  apply hi
  funext w
  rw [hσ]
  let z := η (idem K i) w
  have h : z * z = z := by
    have he : idem K i * idem K i = idem K i := by rw [idem_mul]; simp [idem]
    have hM := congrArg (fun f : (∀ j, K j) => η f w) he
    exact (by simpa [z] using hM)
  have hz : z * (z - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp hz with hz | hz
  · simp [z, hz]
  · have hz' : z = 1 := sub_eq_zero.mp hz
    change star z = z
    simp [hz']

omit [Fintype ι] in
private theorem apply_factors (σ : (∀ j, K j) ≃ₐ[ℚ] (∀ j, K j)) (he : ∀ i, σ (idem K i) = idem K i)
    (i : ι) (a : ∀ j, K j) : σ (Pi.single i (a i)) = Pi.single i ((σ a) i) := by
  rw [← idem_mul, map_mul, he, idem_mul]

private def factorAction (σ : (∀ j, K j) ≃ₐ[ℚ] (∀ j, K j)) (he : ∀ i, σ (idem K i) = idem K i)
    (i : ι) : K i ≃ₐ[ℚ] K i := by
  have he' (i : ι) : σ.symm (idem K i) = idem K i := σ.injective (by rw [σ.apply_symm_apply, he])
  refine { toFun := fun x => σ (Pi.single i x) i
           invFun := fun x => σ.symm (Pi.single i x) i
           left_inv := ?_
           right_inv := ?_
           map_add' := ?_
           map_mul' := ?_
           commutes' := ?_ }
  · intro x
    have h := apply_factors K σ he i (Pi.single i x)
    rw [Pi.single_eq_same] at h
    change σ.symm (Pi.single i (σ (Pi.single i x) i)) i = x
    rw [← h, σ.symm_apply_apply, Pi.single_eq_same]
  · intro x
    have h := apply_factors K σ.symm he' i (Pi.single i x)
    rw [Pi.single_eq_same] at h
    change σ (Pi.single i (σ.symm (Pi.single i x) i)) i = x
    rw [← h, σ.apply_symm_apply, Pi.single_eq_same]
  · intro x y
    rw [Pi.single_mul, map_mul]
    rfl
  · intro x y
    rw [Pi.single_add, map_add]
    rfl
  · intro q
    have h := apply_factors K σ he i (algebraMap ℚ (∀ j, K j) q)
    change σ (Pi.single i (algebraMap ℚ (K i) q)) i = _
    rw [σ.commutes] at h
    exact (congrFun h i).trans (Pi.single_eq_same _ _)

/-- If every complex character is nonreal and the coefficientwise
conjugation descends, the number fields in the product are CM. -/
theorem factors_CM_of_character_conjugation
    (η : (∀ j, K j) →ₐ[ℚ] (ω → ℂ)) (hi : Function.Injective η)
    (σ : (∀ j, K j) ≃ₐ[ℚ] (∀ j, K j)) (hσ : ∀ a w, η (σ a) w = star (η a w))
    (hChar : ∀ (φ : (∀ j, K j) →ₐ[ℚ] ℂ) a, φ (σ a) = star (φ a))
    (hNonreal : ∀ (φ : (∀ j, K j) →ₐ[ℚ] ℂ), ¬ ∀ a, star (φ a) = φ a) :
    ∀ i, IsCMField (K i) := by
  intro i
  let he := idem_fixed K η hi σ hσ
  let τ := factorAction K σ he i
  have ht (a : ∀ j, K j) : τ (a i) = (σ a) i := by
    have h := congrFun (apply_factors K σ he i a) i
    exact h.trans (Pi.single_eq_same _ _)
  have hConj (φ : K i →+* ℂ) : IsConj φ τ := by
    ext a
    let ψ := φ.toRatAlgHom.comp (projection K i)
    have h := hChar ψ (Pi.single i a)
    change φ ((σ (Pi.single i a)) i) = star (φ ((Pi.single i a : ∀ j, K j) i)) at h
    rw [Pi.single_eq_same] at h
    exact h.symm
  have hn : τ ≠ 1 := by
    intro h
    let φ : K i →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    let ψ := φ.toRatAlgHom.comp (projection K i)
    apply hNonreal ψ
    intro a
    have ht' : (σ a) i = a i := by simpa [h] using (ht a).symm
    change star (φ (a i)) = φ (a i)
    have h := (hChar ψ a).symm
    change star (φ (a i)) = φ ((σ a) i) at h
    rwa [ht'] at h
  exact isCMField_of_common_conjugation (K i) τ hn hConj

#print axioms exists_coefficientConjugation
#print axioms factors_CM_of_character_conjugation

end

end Mumford.CMEtaleCharacters
