import MumfordUpstream.AbelianPowerHodgeGroup
import MumfordUpstream.MumfordSemilinearWords
import Mumford.SplitMatrixInner

/-! The semilinear transport of the three labelled split quaternion factors
forces the action on the eight-word standard module up to a common scalar. -/

namespace Mumford.HodgeCircle

open Module Matrix Mumford.PowerTensorCoordinates Mumford.SplitMatrixInner
open Mumford.AbelianPowerHodge
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open scoped MatrixGroups

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private abbrev Word := FactorWord
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SL₂ := SL(2, ℂ)

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- The action of a single labelled matrix factor in a tensor of three. -/
def oneFactorMatrix (i : Fin 3) (M : M₂) (j : Fin 3) : M₂ :=
  if i = j then M else 1

private theorem compose_factor_matrices (π : Equiv.Perm (Fin 3)) (M : Fin 3 → M₂) :
    (fun j => oneFactorMatrix (π 0) (M (π 0)) j *
      (oneFactorMatrix (π 1) (M (π 1)) j * oneFactorMatrix (π 2) (M (π 2)) j)) = M := by
  funext j
  obtain ⟨k, rfl⟩ := π.surjective j
  fin_cases k <;> simp [oneFactorMatrix]

/-- Transport of the three individual matrix actions implies transport of
their tensor product. The multiplication order is immaterial here because
the three factors occupy disjoint positions. -/
theorem factorwise_transport_of_individual_factors (b : Basis Word ℂ (Complexification U))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 3)) (φ : Fin 3 → M₂ ≃+* M₂)
    (h : ∀ i (M : M₂) v,
      scalarConjugate ℚ ℂ U σ (factorwiseAction (singleWordBasis b) (oneFactorMatrix i M) v) =
        factorwiseAction (singleWordBasis b) (oneFactorMatrix (π i) (φ (π i) M))
          (scalarConjugate ℚ ℂ U σ v))
    (M : Fin 3 → M₂) (v : Complexification U) :
    scalarConjugate ℚ ℂ U σ (factorwiseAction (singleWordBasis b) M v) =
      factorwiseAction (singleWordBasis b) (fun l => φ l (M (π.symm l)))
        (scalarConjugate ℚ ℂ U σ v) := by
  let D := singleWordBasis b
  let S := scalarConjugate ℚ ℂ U σ
  let A (i : Fin 3) := factorwiseAction D (oneFactorMatrix i (M i))
  let N (i : Fin 3) := φ i (M (π.symm i))
  let B (i : Fin 3) := factorwiseAction D (oneFactorMatrix i (N i))
  have hSource : factorwiseAction D M v = A 0 (A 1 (A 2 v)) := by
    have e := compose_factor_matrices (Equiv.refl (Fin 3)) M
    change (fun j => oneFactorMatrix 0 (M 0) j * (oneFactorMatrix 1 (M 1) j * oneFactorMatrix 2 (M 2) j)) = M at e
    rw [← e, factorwiseAction_mul, factorwiseAction_mul]
    rfl
  have hTarget : factorwiseAction D N (S v) = B (π 0) (B (π 1) (B (π 2) (S v))) := by
    rw [← compose_factor_matrices π N, factorwiseAction_mul, factorwiseAction_mul]
    rfl
  have hTransfer (i : Fin 3) (u : Complexification U) : S (A i u) = B (π i) (S u) := by
    simpa only [S, A, B, N, π.symm_apply_apply] using h i (M i) u
  change S (factorwiseAction D M v) = factorwiseAction D N (S v)
  rw [hSource, hTarget, hTransfer, hTransfer, hTransfer]

private theorem tensor_matrix_unit (b : Basis Word ℂ (Complexification U))
    (x y : Word) (v : Complexification U) :
    factorwiseAction (singleWordBasis b) (fun l => Matrix.single (x l) (y l) (1 : ℂ)) v = b.repr v y • b x := by
  apply b.repr.injective
  ext w
  have h := factorwiseAction_repr (singleWordBasis b)
    (fun l => Matrix.single (x l) (y l) (1 : ℂ)) v PUnit.unit w
  change b.repr (factorwiseAction (singleWordBasis b) (fun l => Matrix.single (x l) (y l) (1 : ℂ)) v) w =
    ∑ z : Word, (∏ l, Matrix.single (x l) (y l) (1 : ℂ) (w l) (z l)) * b.repr v z at h
  have hprod (z : Word) : (∏ l, Matrix.single (x l) (y l) (1 : ℂ) (w l) (z l)) =
      if w = x ∧ z = y then 1 else 0 := by
    by_cases h₁ : w = x
    · subst w
      by_cases h₂ : z = y
      · simp [h₂, Matrix.single]
      · obtain ⟨i, hi⟩ : ∃ i, z i ≠ y i := by
          by_contra! h
          exact h₂ (funext h)
        simp only [true_and, h₂, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.single, Ne.symm hi])
    · obtain ⟨i, hi⟩ : ∃ i, w i ≠ x i := by
        by_contra! h
        exact h₁ (funext h)
      simp only [h₁, false_and, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.single, Ne.symm hi])
  rw [h]
  by_cases h₁ : w = x
  · subst w
    simp [hprod, Finset.sum_ite_eq']
  · simp [hprod, h₁]

private theorem map_matrix_unit (σ : ℂ ≃ₐ[ℚ] ℂ) (x y : Fin 2) :
    σ.toRingHom.mapMatrix (Matrix.single x y (1 : ℂ)) = Matrix.single x y (1 : ℂ) := by
  ext i j
  change σ (Matrix.single x y (1 : ℂ) i j) = _
  by_cases hi : i = x <;> by_cases hj : j = y <;> simp [Matrix.single, hi, hj, Ne.symm]

/-- Assume the actual coefficient automorphism carries each split matrix
factor to the one indexed by its conjugate embedding, acting semilinearly on
its scalars. Skolem–Noether gives determinant-one gauges. Matrix units
then force the same gauge on every word and a single common scalar. -/
theorem exists_word_comparison_of_factor_transport
    (b : Basis Word ℂ (Complexification U)) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (π : Equiv.Perm (Fin 3)) (φ : Fin 3 → M₂ ≃+* M₂)
    (hScalar : ∀ l (a : ℂ), φ l (algebraMap ℂ M₂ a) = algebraMap ℂ M₂ (σ a))
    (hAction : ∀ (M : Fin 3 → M₂) v,
      scalarConjugate ℚ ℂ U σ (factorwiseAction (singleWordBasis b) M v) =
        factorwiseAction (singleWordBasis b) (fun l => φ l (M (π.symm l))) (scalarConjugate ℚ ℂ U σ v)) :
    ∃ (P : Fin 3 → SL₂) (c : ℂ), c ≠ 0 ∧ ∀ w,
      scalarConjugate ℚ ℂ U σ (b w) = c • factorwiseAction (singleWordBasis b) (fun l => (P l).val)
        (b (w ∘ π.symm)) := by
  choose P hP using fun l => exists_semilinearInnerSL2 σ.toRingEquiv (φ l) (hScalar l)
  let S := scalarConjugate ℚ ℂ U σ
  let D := singleWordBasis b
  let G := tensorStandardRepresentation D P
  have action (M : Fin 3 → M₂) (v : Complexification U) :
      S (factorwiseAction D M v) = G (factorwiseAction D
        (fun l => σ.toRingHom.mapMatrix (M (π.symm l))) (G.symm (S v))) := by
    let N (l : Fin 3) := σ.toRingHom.mapMatrix (M (π.symm l))
    let T (l : Fin 3) := φ l (M (π.symm l))
    have hmult : (factorwiseAction D T).comp (factorwiseAction D (fun l => (P l).val)) =
        (factorwiseAction D (fun l => (P l).val)).comp (factorwiseAction D N) := by
      rw [← factorwiseAction_mul, ← factorwiseAction_mul]
      congr 1
      funext l
      exact hP l (M (π.symm l))
    rw [hAction]
    change factorwiseAction D T (S v) = _
    have := LinearMap.congr_fun hmult (G.symm (S v))
    change factorwiseAction D T (G (G.symm (S v))) = G (factorwiseAction D N (G.symm (S v))) at this
    simpa only [LinearEquiv.apply_symm_apply] using this
  let v := G.symm (S (b 0))
  let c := b.repr v 0
  have hc : S (b 0) = G (c • b 0) := by
    have h := action (fun _ => Matrix.single 0 0 (1 : ℂ)) (b 0)
    simp only [map_matrix_unit] at h
    have hu (u : Complexification U) :
        factorwiseAction D (fun _ => Matrix.single 0 0 (1 : ℂ)) u = b.repr u 0 • b 0 :=
      tensor_matrix_unit b (0 : Word) 0 u
    rw [hu, hu, b.repr_self, Finsupp.single_eq_same, one_smul] at h
    exact h
  have hc0 : c ≠ 0 := by
    intro h
    have hv : S (b 0) = 0 := by simpa [h] using hc
    have hinj : Function.Injective S := by
      apply Function.LeftInverse.injective (g := scalarConjugate ℚ ℂ U σ.symm)
      intro x
      change scalarConjugate ℚ ℂ U σ.symm (scalarConjugate ℚ ℂ U σ x) = x
      refine TensorProduct.inductionOn (motive := fun w : Complexification U =>
        scalarConjugate ℚ ℂ U σ.symm (scalarConjugate ℚ ℂ U σ w) = w) x
        (fun a u => by simp) ?_
      intro x y hx hy
      simp [hx, hy]
    exact b.ne_zero 0 (hinj (hv.trans S.map_zero.symm))
  refine ⟨P, c, hc0, fun w => ?_⟩
  have h := action (fun l => Matrix.single (w l) 0 (1 : ℂ)) (b 0)
  simp only [map_matrix_unit] at h
  change S (factorwiseAction D (fun l => Matrix.single (w l) ((0 : Word) l) (1 : ℂ)) (b 0)) =
    G (factorwiseAction D (fun l => Matrix.single ((w ∘ π.symm) l) ((0 : Word) l) (1 : ℂ)) (G.symm (S (b 0)))) at h
  rw [tensor_matrix_unit, tensor_matrix_unit, b.repr_self, Finsupp.single_eq_same, one_smul, map_smul] at h
  exact h

#print axioms exists_word_comparison_of_factor_transport
#print axioms factorwise_transport_of_individual_factors

private theorem standard_mapped_basis
    (b : Basis (PUnit.{1} × Word) ℂ (Complexification U))
    (E : Complexification U ≃ₗ[ℂ] Complexification U) (g : Fin 3 → SL₂) (v : Complexification U) :
    tensorStandardRepresentation (b.map E) g (E v) = E (tensorStandardRepresentation b g v) := by
  apply (b.map E).repr.injective
  ext ⟨i,w⟩
  change (b.map E).repr (factorwiseAction (b.map E) (fun j => (g j).val) (E v)) (i,w) = _
  rw [factorwiseAction_repr]
  have h (x : Complexification U) : (b.map E).repr (E x) = b.repr x := by
    change b.repr (E.symm (E x)) = b.repr x
    rw [LinearEquiv.symm_apply_apply]
  change _ = (b.map E).repr (E (factorwiseAction b (fun j => (g j).val) v)) (i,w)
  simp only [h, factorwiseAction_repr]

/-- Changing the arithmetic word basis by independent standard factors
preserves the coefficient-conjugation formula. This permits the arithmetic
gauges to be computed before adapting the basis to the active Hodge line. -/
theorem word_comparison_after_standard_gauge
    (b : Basis Word ℂ (Complexification U)) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (π : Equiv.Perm (Fin 3)) (P q : Fin 3 → SL₂) (c : ℂ)
    (hWord : ∀ w, scalarConjugate ℚ ℂ U σ (b w) =
      c • factorwiseAction (singleWordBasis b) (fun l => (P l).val) (b (w ∘ π.symm))) :
    let R := q⁻¹ * transportSplitTensor σ π P q * P
    let t := b.map (tensorStandardRepresentation (singleWordBasis b) q)
    ∀ w, scalarConjugate ℚ ℂ U σ (t w) =
      c • factorwiseAction (singleWordBasis t) (fun l => (R l).val) (t (w ∘ π.symm)) := by
  let D := singleWordBasis b
  let f := tensorStandardRepresentation D
  let S := scalarConjugate ℚ ℂ U σ
  let α := transportSplitTensor σ π P q
  let t := b.map (f q)
  let R := q⁻¹ * α * P
  dsimp only
  intro w
  change S (f q (b w)) = c • tensorStandardRepresentation (singleWordBasis t) R (f q (b (w ∘ π.symm)))
  have hD : singleWordBasis t = D.map (f q) := by
    ext i
    simp [t, D]
  have hF (u : PUnit.{1}) (w : Word) : S (D (u,w)) =
      c • factorwiseAction D (fun l => (P l).val) (D (u,w ∘ π.symm)) := by
    simpa [S, D] using hWord w
  have h := scalarConjugate_tensorStandard D σ π P c hF q (b w)
  change S (f q (b w)) = f α (S (b w)) at h
  let x := b (w ∘ π.symm)
  have hw : S (b w) = c • f P x := hWord w
  have hproduct : α * P = q * R := by simp [R, mul_assoc]
  have hmaps : f α * f P = f q * f R :=
    (f.map_mul α P).symm.trans ((congrArg f hproduct).trans (f.map_mul q R))
  have hb := standard_mapped_basis D (f q) R x
  rw [← hD] at hb
  calc
    _ = f α (S (b w)) := h
    _ = f α (c • f P x) := congrArg (f α) hw
    _ = c • (f α * f P) x := LinearEquiv.map_smul (f α) c (f P x)
    _ = c • (f q * f R) x :=
      congrArg (fun k : Complexification U ≃ₗ[ℂ] Complexification U => c • k x) hmaps
    _ = _ := (congrArg (fun u => c • u) hb).symm

#print axioms word_comparison_after_standard_gauge

end

end Mumford.HodgeCircle
