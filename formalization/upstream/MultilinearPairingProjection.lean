import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.Basis

namespace Mumford.Betti

open LinearMap
open scoped BigOperators

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Scalar multilinear maps are indexed by the coefficient field or
by its identity ring homomorphism, depending on the Mathlib version. -/
abbrev ScalarMultilinearMap {ι : Type} (k : Type) [Field k]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (W : Type) [AddCommGroup W] [Module k W] : Type := by
  first
  | exact MultilinearMap k V W
  | exact MultilinearMap (RingHom.id k) V W

noncomputable section

/-- If a bilinear form on a multilinear image is a nonzero scalar
multiple of the product of nondegenerate factor pairings, its
restriction to the span of that image is nondegenerate. -/
theorem nondegenerate_restrict_span_of_product_pairing
    {k ι : Type} [Field k] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    {W : Type} [AddCommGroup W] [Module k W]
    (L : ScalarMultilinearMap k V W) (B : LinearMap.BilinForm k W) (hRefl : B.IsRefl)
    (Q : ∀ i, LinearMap.BilinForm k (V i)) (hQ : ∀ i, (Q i).Nondegenerate)
    (κ : k) (hκ : κ ≠ 0)
    (hFactor : ∀ a b, B (L a) (L b) = κ * ∏ i, Q i (a i) (b i)) :
    (B.restrict (Submodule.span k (Set.range L))).Nondegenerate := by
  classical
  let J (i : ι) := Fin (Module.finrank k (V i))
  let I := ∀ i, J i
  let v (i : ι) : Module.Basis (J i) k (V i) := Module.finBasis k (V i)
  let a (j : I) : W := L (fun i => v i (j i))
  let b (j : I) : W := L (fun i => ((Q i).toDual (hQ i)).symm ((v i).coord (j i)))
  let S := Submodule.span k (Set.range L)
  have hSpan : Submodule.span k (Set.range a) = S := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact Set.mem_range_self (fun i => v i (j i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      have hx : (fun i => ∑ j, (v i).repr (x i) j • v i j) = x := by
        funext i
        exact (v i).sum_repr (x i)
      rw [← hx, L.map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [L.map_smul_univ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hDual (i j : I) : B (b i) (a j) = if i = j then κ else 0 := by
    change B (L _) (L _) = _
    rw [hFactor]
    simp only [LinearMap.BilinForm.apply_toDual_symm_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs with hij
    · simp [hij]
    · have hne : ∃ l, i l ≠ j l := by
        by_contra! h
        exact hij (funext h)
      obtain ⟨l, hl⟩ := hne
      have hprod : (∏ l, if j l = i l then (1 : k) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (by simp [Ne.symm hl])
      rw [hprod, mul_zero]
  have hRight (x : S) (hz : ∀ y : S, B y x = 0) : x = 0 := by
    obtain ⟨c, hc⟩ := show (x : W) ∈ (Fintype.linearCombination k a).range by
      rw [Fintype.range_linearCombination, hSpan]
      exact x.property
    have hrepr : (x : W) = ∑ i, c i • a i :=
      hc.symm.trans (Fintype.linearCombination_apply k a c)
    have hzero (j : I) : c j = 0 := by
      have hj : b j ∈ S := Submodule.subset_span (Set.mem_range_self _)
      have h := hz ⟨b j, hj⟩
      change B (b j) (x : W) = 0 at h
      rw [hrepr, map_sum] at h
      simp only [map_smul, hDual, smul_eq_mul] at h
      rw [Finset.sum_eq_single j] at h
      · simp only [ite_true] at h
        exact (mul_eq_zero.mp h).resolve_right hκ
      · intro i _ hij
        simp [hij.symm]
      · simp
    apply Subtype.ext
    simpa only [hzero, zero_smul, Finset.sum_const_zero, Submodule.coe_zero] using hrepr
  refine ⟨fun x hx => hRight x (fun y => ?_), fun x hx => hRight x hx⟩
  exact hRefl x y (hx y)

#print axioms nondegenerate_restrict_span_of_product_pairing

end

end Mumford.Betti
