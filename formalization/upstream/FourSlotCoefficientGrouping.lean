import MumfordUpstream.FourSlotCoefficientEvaluation
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Grouping the crossed geometric factors over the coefficient field -/

namespace Mumford.AllPowersPairings

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.SlotInvariants
open Mumford.Betti (pullback)
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev H (X : Variety) (n : ℕ) := K ⊗[ℚ] X.rationalCohomology n

/-- Alternating the geometric factors gives the same permutation sign
over the splitting field as over the rationals. -/
theorem coefficientOrderedSlotCup_permutation (A : AbelianVariety) {J : HodgeOne A}
    (C : CupComparison A J) (n : ℕ) (v : Fin n → H K A.variety 1) (π : Equiv.Perm (Fin n)) :
    coefficientOrderedSlotCup K A.variety n (v ∘ π) = π.sign • coefficientOrderedSlotCup K A.variety n v := by
  let Ω := coefficientOrderedSlotCup K A.variety n
  let S := Ω.domDomCongr π
  let T := π.sign • Ω
  let b := Module.Basis.ofVectorSpace ℚ (A.variety.rationalCohomology 1)
  have h : S = T := by
    apply Module.Basis.ext_multilinear (fun _ => b.baseChange K)
    intro w
    let u (i : Fin n) := b (w i)
    simp only [S, T, MultilinearMap.domDomCongr_apply, Module.Basis.baseChange_apply,
      smul_apply]
    change Ω (fun i => (1 : K) ⊗ₜ[ℚ] u (π i)) = π.sign • Ω (fun i => (1 : K) ⊗ₜ[ℚ] u i)
    rw [coefficientOrderedSlotCup_rational, coefficientOrderedSlotCup_rational]
    have hp := orderedDegreeOneCup_permutation A C n u π
    change orderedDegreeOneCup A.variety n (fun i => u (π i)) =
      π.sign • orderedDegreeOneCup A.variety n u at hp
    rw [hp]
    change (TensorProduct.mk ℚ K (A.variety.rationalCohomology n) 1)
        (π.sign • orderedDegreeOneCup A.variety n u) = _
    simp only [Units.smul_def, map_zsmul]
    rfl
  exact congrArg (fun (f : MultilinearMap (by first | exact RingHom.id K | exact K) (fun _ : Fin n => H K A.variety 1) (H K A.variety n)) => f v) h

/-- The two groups of pulled-back degree-one classes have the genuine
external cup after extension to the splitting field. -/
theorem coefficientNativeExternalCup_orderedSlotCup (X Y : Variety) (m n : ℕ)
    (u : Fin m → H K X 1) (v : Fin n → H K Y 1) :
    coefficientOrderedSlotCup K (nativeProduct X Y) (m + n)
      (Fin.append (fun i => (pullback (nativeProductFst X Y) 1).baseChange K (u i))
        (fun i => (pullback (nativeProductSnd X Y) 1).baseChange K (v i))) =
      coefficientNativeExternalCup K X Y m n (coefficientOrderedSlotCup K X m u)
        (coefficientOrderedSlotCup K Y n v) := by
  let Z := nativeProduct X Y
  let E₀ := coefficientOrderedSlotCup K X m
  let E₁ := coefficientOrderedSlotCup K Y n
  let F := coefficientNativeExternalCup K X Y m n
  let D := H K X 1 × H K Y 1
  let p : D →ₗ[K] H K X 1 := LinearMap.fst K (H K X 1) (H K Y 1)
  let q : D →ₗ[K] H K Y 1 := LinearMap.snd K (H K X 1) (H K Y 1)
  let i : Fin m ⊕ Fin n → D →ₗ[K] H K Z 1 := Sum.elim
    (fun _ => ((pullback (nativeProductFst X Y) 1).baseChange K).comp p)
    (fun _ => ((pullback (nativeProductSnd X Y) 1).baseChange K).comp q)
  let L := ((coefficientOrderedSlotCup K Z (m + n)).domDomCongr finSumFinEquiv.symm).compLinearMap i
  let M : H K X m →ₗ[K] MultilinearMap (by first | exact RingHom.id K | exact K) (fun _ : Fin n => D) (H K Z (m + n)) :=
    { toFun := fun x => (F x).compMultilinearMap (E₁.compLinearMap (fun _ => q))
      map_add' := by intro x y; ext w; simp
      map_smul' := by intro c x; ext w; simp }
  let R : MultilinearMap (by first | exact RingHom.id K | exact K) (fun _ : Fin m ⊕ Fin n => D) (H K Z (m + n)) :=
    (M.compMultilinearMap (E₀.compLinearMap (fun _ => p))).uncurrySum
  have hL (w : Fin m ⊕ Fin n → D) : L w = coefficientOrderedSlotCup K Z (m + n)
      (Fin.append (fun j => (pullback (nativeProductFst X Y) 1).baseChange K ((w (.inl j)).1))
        (fun j => (pullback (nativeProductSnd X Y) 1).baseChange K ((w (.inr j)).2))) := by
    change (coefficientOrderedSlotCup K Z (m + n))
      (fun j => i (finSumFinEquiv.symm j) (w (finSumFinEquiv.symm j))) = _
    apply congrArg (coefficientOrderedSlotCup K Z (m + n))
    funext j
    refine Fin.addCases (m := m) (n := n) (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
      rfl
    · rw [Fin.append_right, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
      rfl
  have hR (w : Fin m ⊕ Fin n → D) : R w = F (E₀ (fun j => (w (.inl j)).1))
      (E₁ (fun j => (w (.inr j)).2)) := rfl
  let bX := Module.Basis.ofVectorSpace ℚ (X.rationalCohomology 1)
  let bY := Module.Basis.ofVectorSpace ℚ (Y.rationalCohomology 1)
  let b := (bX.baseChange K).prod (bY.baseChange K)
  have h : L = R := by
    apply Module.Basis.ext_multilinear (fun _ => b)
    intro w
    let a (j : Fin m) := Sum.elim (fun l => bX l) (fun _ => 0) (w (.inl j))
    let d (j : Fin n) := Sum.elim (fun _ => 0) (fun l => bY l) (w (.inr j))
    rw [hL,hR]
    have hX (j : Fin m) : (b (w (.inl j))).1 = (1 : K) ⊗ₜ[ℚ] a j := by
      cases h : w (.inl j) <;> simp only [a, h, Sum.elim_inl, Sum.elim_inr, b,
        Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inr_fst, Module.Basis.baseChange_apply,
        TensorProduct.tmul_zero]
    have hY (j : Fin n) : (b (w (.inr j))).2 = (1 : K) ⊗ₜ[ℚ] d j := by
      cases h : w (.inr j) <;> simp only [d, h, Sum.elim_inl, Sum.elim_inr, b,
        Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_snd, Module.Basis.baseChange_apply,
        TensorProduct.tmul_zero]
    simp only [hX, hY]
    change coefficientOrderedSlotCup K Z (m + n)
      (Fin.append (fun j => (pullback (nativeProductFst X Y) 1).baseChange K ((1 : K) ⊗ₜ[ℚ] a j))
        (fun j => (pullback (nativeProductSnd X Y) 1).baseChange K ((1 : K) ⊗ₜ[ℚ] d j))) =
        F (E₀ (fun j => (1 : K) ⊗ₜ[ℚ] a j)) (E₁ (fun j => (1 : K) ⊗ₜ[ℚ] d j))
    simp only [LinearMap.baseChange_tmul]
    rw [show (Fin.append (fun j => (1 : K) ⊗ₜ[ℚ] pullback (nativeProductFst X Y) 1 (a j))
        (fun j => (1 : K) ⊗ₜ[ℚ] pullback (nativeProductSnd X Y) 1 (d j))) =
        (fun j => (1 : K) ⊗ₜ[ℚ] Fin.append (fun j => pullback (nativeProductFst X Y) 1 (a j))
          (fun j => pullback (nativeProductSnd X Y) 1 (d j)) j) by
      funext j
      refine Fin.addCases (m := m) (n := n) (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
      · simp only [Fin.append_right], coefficientOrderedSlotCup_rational]
    simp only [E₀,E₁,F,coefficientOrderedSlotCup_rational,coefficientNativeExternalCup_tmul,one_mul]
    exact congrArg (fun z => (1 : K) ⊗ₜ[ℚ] z) (nativeExternalCup_orderedDegreeOneCup X Y m n a d)
  let w : Fin m ⊕ Fin n → D := Sum.elim (fun j => (u j, 0)) (fun j => (0, v j))
  exact (hL w).symm.trans
    ((congrArg (fun (f : MultilinearMap (by first | exact RingHom.id K | exact K) (fun _ : Fin m ⊕ Fin n => D) (H K Z (m+n))) => f w) h).trans (hR w))

private theorem baseChangedPullback_comp {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (n : ℕ) : (pullback (f ≫ g) n).baseChange K = ((pullback f n).baseChange K).comp ((pullback g n).baseChange K) := by
  have h : pullback (f ≫ g) n = (pullback f n).comp (pullback g n) :=
    congrArg ModuleCat.Hom.hom ((Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) n).map_comp g.op f.op)
  rw [h, LinearMap.baseChange_comp]

/-- The ten labelled Betti vectors on one geometric half product, grouped
as the two native degree-five words with the required orientation sign. -/
theorem fourSlot_coefficientOrderedHalfCup (B E : AbelianVariety) {J : HodgeOne (halfProduct B E 1)}
    (C : CupComparison (halfProduct B E 1) J)
    (σ : SlotPerm (Fin 3) (Fin 2))
    (u : ∀ j : Fin 5, Fin 2 → H K (auxiliaryFactor B E j).variety 1) :
    let S := (auxiliaryProduct B E).variety
    let V (i : Fin 10) : H K (halfProduct B E 1).variety 1 :=
      let j := (pairingIndices 1 i).1
      let k := (pairingIndices 1 i).2
      (pullback (halfLabelProjection B E 1 j (secondIndex σ j k)) 1).baseChange K (u j k)
    coefficientOrderedSlotCup K (halfProduct B E 1).variety 10 V =
      (halfGroupingPermutation σ).sign⁻¹ • coefficientNativeExternalCup K S S 5 5
        (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => u j ((labelPermutation σ j).symm 0)))
        (nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => u j ((labelPermutation σ j).symm 1))) := by
  dsimp only
  let S := (auxiliaryProduct B E).variety
  let V (i : Fin 10) : H K (halfProduct B E 1).variety 1 :=
    let j := (pairingIndices 1 i).1
    let k := (pairingIndices 1 i).2
    (pullback (halfLabelProjection B E 1 j (secondIndex σ j k)) 1).baseChange K (u j k)
  let π := halfGroupingPermutation σ
  let g (k : Fin 2) (j : Fin 5) : H K S 1 :=
    (pullback (factorProjection 4 (auxiliaryFactor B E) j) 1).baseChange K (u j ((labelPermutation σ j).symm k))
  let evaluate (q : Fin 5 × Fin 2) : H K (halfProduct B E 1).variety 1 :=
    (pullback (halfLabelProjection B E 1 q.1 (secondIndex σ q.1 q.2)) 1).baseChange K (u q.1 q.2)
  have h : V ∘ π =
      Fin.append (fun j => (pullback (nativeProductFst S S) 1).baseChange K (g 0 j))
        (fun j => (pullback (nativeProductSnd S S) 1).baseChange K (g 1 j)) := by
    funext i
    refine Fin.addCases (m := 5) (n := 5) (fun j => ?_) (fun j => ?_) i
    · change evaluate (pairingIndices 1 (π (Fin.castAdd 5 j))) = _
      rw [Fin.append_left, halfGroupingPermutation_left]
      dsimp only [evaluate]
      rw [secondIndex_labelPermutation_symm]
      change (pullback (nativeProductFst S S ≫ factorProjection 4 (auxiliaryFactor B E) j) 1).baseChange K _ = _
      rw [baseChangedPullback_comp]
      rfl
    · change evaluate (pairingIndices 1 (π (Fin.natAdd 5 j))) = _
      rw [Fin.append_right, halfGroupingPermutation_right]
      dsimp only [evaluate]
      rw [secondIndex_labelPermutation_symm]
      change (pullback ((nativeProductSnd S S ≫ 𝟙 S.toOver) ≫ factorProjection 4 (auxiliaryFactor B E) j) 1).baseChange K _ = _
      rw [Category.comp_id, baseChangedPullback_comp]
      rfl
  have hPerm := coefficientOrderedSlotCup_permutation K (halfProduct B E 1) C 10 V π
  rw [h] at hPerm
  have hGroup := coefficientNativeExternalCup_orderedSlotCup K S S 5 5 (g 0) (g 1)
  have he := hGroup.symm.trans hPerm
  simp only [nativeH1ProductClass_eq_coefficientOrderedSlotCup]
  exact (inv_smul_smul π.sign (coefficientOrderedSlotCup K (halfProduct B E 1).variety 10 V)).symm.trans
    (congrArg (π.sign⁻¹ • ·) he.symm)

#print axioms coefficientOrderedSlotCup_permutation
#print axioms coefficientNativeExternalCup_orderedSlotCup
#print axioms fourSlot_coefficientOrderedHalfCup

end

end Mumford.AllPowersPairings
