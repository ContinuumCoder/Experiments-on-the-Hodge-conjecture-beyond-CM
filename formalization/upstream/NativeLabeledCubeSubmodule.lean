import MumfordUpstream.NativeSlotCoefficientNormalization

/-! # The rational subspace defined by a projection on actual Künneth words -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.Betti (pullback)
open Mumford.GeometricCorrespondences (orderedDegreeOneCup)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable (n : ℕ) (A : Fin (n + 1) → AbelianVariety)

private abbrev V := (finiteProduct n A).variety.rationalCohomology (n + 1)

private def rationalNativeWord (v : ∀ j, (A j).variety.rationalCohomology 1) : V n A :=
  orderedDegreeOneCup (finiteProduct n A).variety (n + 1)
    (fun j => pullback (factorProjection n A j) 1 (v j))

/-- The rational span of the projected multidegree \((1,\ldots,1)\)
words. Restricting to this multidegree removes all other Künneth terms
even if the geometric projector acts on them. -/
def nativeWordImage (D : Module.End ℚ (V n A)) : Submodule ℚ (V n A) :=
  Submodule.span ℚ (Set.range fun v => D (rationalNativeWord n A v))

/-- The multilinear cup of the factorwise degree-one classes in the
complexification of genuine product cohomology. -/
def complexNativeWord : MultilinearMap ℂ
    (fun j => ℂ ⊗[ℚ] (A j).variety.rationalCohomology 1) (ℂ ⊗[ℚ] (V n A)) :=
  (coefficientOrderedSlotCup ℂ (finiteProduct n A).variety (n + 1)).compLinearMap
    (fun j => (pullback (factorProjection n A j) 1).baseChange ℂ)

theorem complexNativeWord_apply (v : ∀ j, ℂ ⊗[ℚ] (A j).variety.rationalCohomology 1) :
    complexNativeWord n A v = nativeH1ProductClass ℂ n A v := by
  rw [nativeH1ProductClass_eq_coefficientOrderedSlotCup]
  rfl

/-- Over the complex numbers the same subspace is spanned by all
projected decomposable words, with the same rationally defined projector. -/
theorem nativeWordImage_complexification (D : Module.End ℚ (V n A)) :
    ((nativeWordImage n A D).subtype.baseChange ℂ).range =
      Submodule.span ℂ (Set.range fun v =>
        D.baseChange ℂ (nativeH1ProductClass ℂ n A v)) := by
  classical
  let U := nativeWordImage n A D
  let L := (U.subtype.baseChange ℂ).range
  let Q := Submodule.span ℂ (Set.range fun v => D.baseChange ℂ (nativeH1ProductClass ℂ n A v))
  change L = Q
  apply le_antisymm
  · intro u hu
    obtain ⟨x,rfl⟩ := hu
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | tmul a x =>
      rw [LinearMap.baseChange_tmul]
      have h₁ (y : V n A) (hx : y ∈ U) : (1 : ℂ) ⊗ₜ[ℚ] y ∈ Q := by
        change y ∈ Submodule.span ℚ (Set.range fun v => D (rationalNativeWord n A v)) at hx
        induction hx using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨v,rfl⟩ := hu
          apply Submodule.subset_span
          refine ⟨fun j => (1 : ℂ) ⊗ₜ[ℚ] v j, ?_⟩
          change D.baseChange ℂ (nativeH1ProductClass ℂ n A
            (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j)) = (1 : ℂ) ⊗ₜ[ℚ] D (rationalNativeWord n A v)
          rw [nativeH1ProductClass_on_rational, LinearMap.baseChange_tmul]
          rfl
        | zero => simp
        | add u v hu hv hu' hv' =>
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem _ hu' hv'
        | smul t u hu hu' =>
          rw [TensorProduct.tmul_smul]
          exact Submodule.smul_of_tower_mem _ t hu'
      change a ⊗ₜ[ℚ] (x : V n A) ∈ Q
      rw [show a ⊗ₜ[ℚ] (x : V n A) = a • ((1 : ℂ) ⊗ₜ[ℚ] (x : V n A)) from by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ a (h₁ _ x.property)
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    let Ω := complexNativeWord n A
    let f := L.mkQ.comp (D.baseChange ℂ)
    let B (j : Fin (n+1)) := Basis.ofVectorSpace ℚ ((A j).variety.rationalCohomology 1)
    have hΩ : f.compMultilinearMap Ω = 0 := by
      apply Basis.ext_multilinear (fun j => (B j).baseChange ℂ)
      intro i
      simp only [Basis.baseChange_apply, LinearMap.compMultilinearMap_apply, complexNativeWord_apply, Ω,
        nativeH1ProductClass_on_rational, _root_.zero_apply]
      change L.mkQ ((D.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] (rationalNativeWord n A (fun j => B j (i j))))) = 0
      rw [LinearMap.baseChange_tmul]
      apply (Submodule.Quotient.mk_eq_zero (p := L)).mpr
      let u : U := ⟨D (rationalNativeWord n A (fun j => B j (i j))),
        Submodule.subset_span (Set.mem_range_self _)⟩
      exact ⟨(1 : ℂ) ⊗ₜ[ℚ] u, by rw [LinearMap.baseChange_tmul]; rfl⟩
    have h := congrArg (fun (G : MultilinearMap ℂ _ _) => G v) hΩ
    simp only [LinearMap.compMultilinearMap_apply, _root_.zero_apply, f, LinearMap.comp_apply,
      Ω, complexNativeWord_apply] at h
    exact (Submodule.Quotient.mk_eq_zero (p := L)).mp h

/-- Every projected geometric word lifts to the complexification of the
rational projected Künneth subspace. -/
theorem nativeWordImage_exists_lift (D : Module.End ℚ (V n A))
    (v : ∀ j, ℂ ⊗[ℚ] (A j).variety.rationalCohomology 1) :
    ∃ u : ℂ ⊗[ℚ] nativeWordImage n A D,
      ((nativeWordImage n A D).subtype.baseChange ℂ) u = D.baseChange ℂ (nativeH1ProductClass ℂ n A v) := by
  change D.baseChange ℂ (nativeH1ProductClass ℂ n A v) ∈ ((nativeWordImage n A D).subtype.baseChange ℂ).range
  rw [nativeWordImage_complexification n A D]
  exact Submodule.subset_span (Set.mem_range_self _)

#print axioms nativeWordImage_complexification
#print axioms nativeWordImage_exists_lift

/-- Any chosen complex basis in each factor suffices to span the
complexification of the projected rational Künneth subspace. -/
theorem nativeWordImage_complexification_eq_span_basis
    (D : Module.End ℚ (V n A)) {I : Fin (n + 1) → Type*}
    (b : ∀ j, Basis (I j) ℂ (ℂ ⊗[ℚ] (A j).variety.rationalCohomology 1)) :
    ((nativeWordImage n A D).subtype.baseChange ℂ).range =
      Submodule.span ℂ (Set.range fun i : ∀ j, I j =>
        D.baseChange ℂ (nativeH1ProductClass ℂ n A (fun j => b j (i j)))) := by
  rw [nativeWordImage_complexification]
  let Q := Submodule.span ℂ (Set.range fun i : ∀ j, I j =>
    D.baseChange ℂ (nativeH1ProductClass ℂ n A (fun j => b j (i j))))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    let Ω := complexNativeWord n A
    let f := Q.mkQ.comp (D.baseChange ℂ)
    have he : f.compMultilinearMap Ω = 0 := by
      apply Basis.ext_multilinear b
      intro i
      simp only [LinearMap.compMultilinearMap_apply, complexNativeWord_apply, Ω, _root_.zero_apply]
      change Q.mkQ (D.baseChange ℂ (nativeH1ProductClass ℂ n A (fun j => b j (i j)))) = 0
      exact (Submodule.Quotient.mk_eq_zero (p := Q)).mpr (Submodule.subset_span (Set.mem_range_self i))
    have h := congrArg (fun (G : MultilinearMap ℂ _ _) => G v) he
    simp only [LinearMap.compMultilinearMap_apply, _root_.zero_apply, f, LinearMap.comp_apply,
      Ω, complexNativeWord_apply] at h
    exact (Submodule.Quotient.mk_eq_zero (p := Q)).mp h
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (fun j => b j (i j)))

#print axioms nativeWordImage_complexification_eq_span_basis

/-- A finite field-label criterion for a rational projector can be
checked on the factorwise embedding bases. The resulting subspace is
spanned over the complex numbers by the words that pass that criterion. -/
theorem nativeWordImage_complexification_eq_span_selected
    (D P : Module.End ℚ (V n A)) {I : Fin (n + 1) → Type*}
    (b : ∀ j, Basis (I j) ℂ (ℂ ⊗[ℚ] (A j).variety.rationalCohomology 1))
    (keep : (∀ j, I j) → Prop) [DecidablePred keep]
    (h : ∀ i, D.baseChange ℂ (nativeH1ProductClass ℂ n A (fun j => b j (i j))) =
      if keep i then P.baseChange ℂ (nativeH1ProductClass ℂ n A (fun j => b j (i j))) else 0) :
    ((nativeWordImage n A D).subtype.baseChange ℂ).range =
      Submodule.span ℂ (Set.range fun i : {i : (∀ j, I j) // keep i} =>
        P.baseChange ℂ (nativeH1ProductClass ℂ n A (fun j => b j (i.val j)))) := by
  rw [nativeWordImage_complexification_eq_span_basis n A D b]
  let c (i : ∀ j, I j) := nativeH1ProductClass ℂ n A (fun j => b j (i j))
  let L := Submodule.span ℂ (Set.range fun i : ∀ j, I j => D.baseChange ℂ (c i))
  let Q := Submodule.span ℂ (Set.range fun i : {i : (∀ j, I j) // keep i} => P.baseChange ℂ (c i.val))
  change L = Q
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D.baseChange ℂ (c i) ∈ Q
    have he : D.baseChange ℂ (c i) = if keep i then P.baseChange ℂ (c i) else 0 := h i
    rw [he]
    by_cases hi : keep i
    · rw [if_pos hi]
      exact Submodule.subset_span (Set.mem_range_self (⟨i,hi⟩ : {k : (∀ j, I j) // keep k}))
    · rw [if_neg hi]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    change P.baseChange ℂ (c i) ∈ L
    have he : D.baseChange ℂ (c i) = if keep i then P.baseChange ℂ (c i) else 0 := h i
    rw [if_pos hi] at he
    rw [← he]
    exact Submodule.subset_span (Set.mem_range_self i)

#print axioms nativeWordImage_complexification_eq_span_selected

end

end Mumford.AbelianProducts
