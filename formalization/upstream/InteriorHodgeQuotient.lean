import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Strictness on the interior image from complementary Hodge components
and the Poincaré annihilator description of the restriction kernel. -/

namespace MumfordUpstream.InteriorHodgeQuotient

open scoped BigOperators

noncomputable section

variable {k A W : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup W] [Module k W]
  {I : Type*} [Fintype I] [DecidableEq I]
  (P : I → Module.End k A) (V : Submodule k A) (r : A →ₗ[k] W)

/-- In a finite decomposition, a subspace containing all components except
one is stable under each projector. -/
theorem interiorStable_of_nonmiddle (m : I) (hSum : ∀ a : A, ∑ i, P i a = a)
    (hV : ∀ i : I, i ≠ m → LinearMap.range (P i) ≤ V) (i : I) {a : A} (ha : a ∈ V) :
    P i a ∈ V := by
  by_cases hi : i = m
  · subst i
    have hOthers : ∑ j ∈ Finset.univ.erase m, P j a ∈ V :=
      V.sum_mem (fun j hj => hV j (Finset.ne_of_mem_erase hj) ⟨a,rfl⟩)
    have h : (∑ j ∈ Finset.univ.erase m, P j a) + P m a = a :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ m)).trans (hSum a)
    have he : P m a = a - (∑ j ∈ Finset.univ.erase m, P j a) := by
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
    exact he ▸ V.sub_mem ha hOthers
  · exact hV i hi ⟨a,rfl⟩

/-- Orthogonality of all noncomplementary summands identifies the adjoint
of each projector with the complementary projector. -/
theorem projectors_adjoint_of_noncomplementary_zero (partner : I → I)
    (hPartner : Function.Involutive partner) (B : A →ₗ[k] Module.Dual k A)
    (hSum : ∀ a : A, ∑ i, P i a = a)
    (hZero : ∀ (i j : I), j ≠ partner i → ∀ a b : A, B (P i a) (P j b) = 0)
    (i : I) (a b : A) : B (P i a) b = B a (P (partner i) b) := by
  have h₀ : B (P i a) b = B (P i a) (P (partner i) b) := by
    calc
      _ = ∑ j, B (P i a) (P j b) := by rw [← map_sum,hSum]
      _ = _ := Finset.sum_eq_single (partner i) (fun j _ h => hZero i j h a b)
        (fun h => (h (Finset.mem_univ _)).elim)
  have h₁ : B a (P (partner i) b) = B (P i a) (P (partner i) b) := by
    calc
      _ = ∑ j, B (P j a) (P (partner i) b) := by
        change _ = ∑ j, B.flip (P (partner i) b) (P j a)
        rw [← map_sum,hSum]
        rfl
      _ = _ := by
        apply Finset.sum_eq_single i
        · intro j _ h
          exact hZero j (partner i) (fun h' => h (hPartner.injective h').symm) a b
        · exact fun h => (h (Finset.mem_univ _)).elim
  exact h₀.trans h₁.symm

omit [Fintype I] [DecidableEq I] in
/-- Stability of the compact-support image and the Hodge adjointness of
complementary projectors give stability of the actual restriction kernel. -/
theorem restrictionKernelStable_of_orthogonal (partner : I → I) (B : A →ₗ[k] Module.Dual k A)
    (hP : ∀ i : I, ∀ a ∈ V, P i a ∈ V)
    (hB : ∀ (i : I) (a v : A), B (P i a) v = B a (P (partner i) v))
    (hK : ∀ a : A, r a = 0 ↔ ∀ v ∈ V, B a v = 0)
    (i : I) {a : A} (ha : r a = 0) : r (P i a) = 0 := by
  apply (hK _).mpr
  intro v hv
  rw [hB]
  exact (hK a).mp ha _ (hP (partner i) v hv)

omit [Fintype I] [DecidableEq I] in
/-- The images of the ambient Hodge projectors on the interior quotient
are independent of the representative in the compact-support image. -/
theorem interiorProjector_wellDefined
    (hK : ∀ i : I, ∀ a : A, r a = 0 → r (P i a) = 0)
    (i : I) {a b : A} (h : r a = r b) : r (P i a) = r (P i b) := by
  have hs := hK i (a - b) (by rw [map_sub,h,sub_self])
  rw [map_sub, map_sub, sub_eq_zero] at hs
  exact hs

/-- In the interior quotient, a class whose excluded Hodge components
vanish admits a representative in the included compact Hodge components. -/
theorem exists_filtrationLift_of_componentVanishing (F : Finset I) (hSum : ∀ a : A, ∑ i, P i a = a)
    (hP : ∀ i : I, ∀ a ∈ V, P i a ∈ V) (a : A) (ha : a ∈ V)
    (hz : ∀ i ∉ F, r (P i a) = 0) :
    ∃ b ∈ V, b ∈ ⨆ i ∈ F, LinearMap.range (P i) ∧ r b = r a := by
  let b := ∑ i ∈ F, P i a
  have hb : b ∈ V := V.sum_mem (fun i _ => hP i a ha)
  have hrange : b ∈ ⨆ i ∈ F, LinearMap.range (P i) := by
    apply Submodule.sum_mem
    intro i hi
    have h : LinearMap.range (P i) ≤ ⨆ j ∈ F, LinearMap.range (P j) :=
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    exact h ⟨a,rfl⟩
  refine ⟨b,hb,hrange,?_⟩
  have hSum' : ∑ i, r (P i a) = r a := by
    rw [← map_sum, hSum]
  rw [show r b = ∑ i ∈ F, r (P i a) from map_sum r _ _, ← hSum']
  exact Finset.sum_subset (Finset.subset_univ F) (fun i _ hi => hz i hi)

#print axioms interiorStable_of_nonmiddle
#print axioms projectors_adjoint_of_noncomplementary_zero
#print axioms restrictionKernelStable_of_orthogonal
#print axioms exists_filtrationLift_of_componentVanishing

end
end MumfordUpstream.InteriorHodgeQuotient
