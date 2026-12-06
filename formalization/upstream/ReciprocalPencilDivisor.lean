import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.DivisorOpenRestriction
import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.DivisorInverse
import OAI.AlgebraicGeometry.Divisors.LineBundles.RegularDivisor
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The two regular equations of a pencil compute its rational divisor
on the union of the corresponding open charts. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles
open RationalDivisorRestriction.BundleCycles
open Principal.DivisorOpenRestriction.BundleCycles
open Principal.DivisorInverse.BundleCycles.PrincipalDivisorInverse
open RegularDivisor.BundleCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem regularPrincipalPointDivisor_nonnegative (Y : Scheme.{0})
    [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y] (a : Γ(Y, ⊤)) (ha : a ≠ 0) (y : Y) :
    0 ≤ rationalPrincipalPointDivisor Y (globalFunctionFieldElement Y a) y := by
  rw [rationalPrincipalPointDivisor_apply]
  exact_mod_cast regularFunctionDivisor_nonnegative Y a ha y

/-- A regular fibre which cuts out the closed point of the
codimension-one local ring appears with multiplicity one. -/
theorem regularPrincipalPointDivisor_coeff_one_of_maximalIdeal (Y : Scheme)
    [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y] (a : Γ(Y, ⊤)) (ha : a ≠ 0)
    (y : Y)
    (hMax : Ideal.span {Y.presheaf.germ ⊤ y (by trivial) a} =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) :
    rationalPrincipalPointDivisor Y (globalFunctionFieldElement Y a) y = 1 := by
  let R := Y.presheaf.stalk y
  let q := Y.presheaf.germ ⊤ y (by trivial) a
  have hq : q ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral Y y (by trivial))).mpr ha
  have hMem : q ∈ IsLocalRing.maximalIdeal R := by
    rw [← hMax]
    exact Ideal.subset_span (Set.mem_singleton q)
  have hNonunit : ¬ IsUnit q := hMem
  have hh := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hq) hNonunit
  rw [hMax] at hh
  have hh' : (↑(IsLocalRing.maximalIdeal R).height : WithBot ℕ∞) = 1 := by exact_mod_cast hh
  rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hh'
  change ringKrullDim (Y.presheaf.stalk y) = 1 at hh'
  rw [ringKrullDim_stalk_eq_coheight] at hh'
  have hy : Order.coheight y = 1 := by exact_mod_cast hh'
  have hL : Module.length R (R ⧸ IsLocalRing.maximalIdeal R) = 1 := by
    rw [Module.length_eq_one_iff,
      isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := R ⧸ IsLocalRing.maximalIdeal R)
        Ideal.Quotient.mk_surjective]
    let := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
    infer_instance
  have hCoeff : regularFunctionDivisor Y a y = 1 := by
    rw [regularFunctionDivisor_coeff_length Y a ha y hy, hMax, hL]
    rfl
  rw [rationalPrincipalPointDivisor_apply]
  exact_mod_cast hCoeff

/-- When a rational function and its inverse are regular on two opens
covering the scheme, its principal divisor is the zero cycle minus
the pole cycle, with the actual local multiplicities. -/
theorem principalPointDivisor_eq_reciprocalRegularDivisors {X U V : Scheme.{0}}
    [IsIntegral X] [IsIntegral U] [IsIntegral V]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian U]
    [AlgebraicGeometry.IsNoetherian V]
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    (hCover : ∀ x : X, x ∈ Set.range i ∨ x ∈ Set.range j)
    (a : Γ(U, ⊤)) (ha : a ≠ 0) (b : Γ(V, ⊤)) (hb : b ≠ 0) (g : X.functionField)
    (hFinite : openFunctionFieldMap i g = globalFunctionFieldElement U a)
    (hInfinite : openFunctionFieldMap j g⁻¹ = globalFunctionFieldElement V b) :
    rationalPrincipalPointDivisor X g =
      Finsupp.mapDomain i (rationalPrincipalPointDivisor U (globalFunctionFieldElement U a)) -
        Finsupp.mapDomain j (rationalPrincipalPointDivisor V (globalFunctionFieldElement V b)) := by
  classical
  let D := rationalPrincipalPointDivisor X g
  let A := rationalPrincipalPointDivisor U (globalFunctionFieldElement U a)
  let B := rationalPrincipalPointDivisor V (globalFunctionFieldElement V b)
  have hU (u : U) : D (i u) = A u := by
    have h := DFunLike.congr_fun (rationalPrincipalPointDivisor_openRestriction i g) u
    change D (i u) = rationalPrincipalPointDivisor U (openFunctionFieldMap i g) u at h
    rw [hFinite] at h
    exact h
  have hV (v : V) : -D (j v) = B v := by
    have h := DFunLike.congr_fun (rationalPrincipalPointDivisor_openRestriction j g⁻¹) v
    change rationalPrincipalPointDivisor X g⁻¹ (j v) =
      rationalPrincipalPointDivisor V (openFunctionFieldMap j g⁻¹) v at h
    rw [rationalPrincipalPointDivisor_inv, Finsupp.neg_apply, hInfinite] at h
    exact h
  have hi (u : U) : Finsupp.mapDomain i A (i u) = A u :=
    Finsupp.mapDomain_apply_of_injective i.isOpenEmbedding.injective A u
  have hj (v : V) : Finsupp.mapDomain j B (j v) = B v :=
    Finsupp.mapDomain_apply_of_injective j.isOpenEmbedding.injective B v
  change D = Finsupp.mapDomain i A - Finsupp.mapDomain j B
  ext x
  rw [Finsupp.sub_apply]
  by_cases hx : x ∈ Set.range i
  · obtain ⟨u, rfl⟩ := hx
    have hz : Finsupp.mapDomain j B (i u) = 0 := by
      by_cases hOverlap : i u ∈ Set.range j
      · obtain ⟨v, hv⟩ := hOverlap
        have hPos : 0 ≤ D (i u) := (hU u).symm ▸ regularPrincipalPointDivisor_nonnegative U a ha u
        have hNeg : 0 ≤ -D (i u) := by
          rw [← hv, hV v]
          exact regularPrincipalPointDivisor_nonnegative V b hb v
        have hZero := le_antisymm (neg_nonneg.mp hNeg) hPos
        rw [← hv, hj, ← hV, hv, hZero, neg_zero]
      · exact Finsupp.mapDomain_of_notMem_range B _ hOverlap
    rw [hi, hz, sub_zero, hU]
  · obtain ⟨v, rfl⟩ := (hCover x).resolve_left hx
    rw [Finsupp.mapDomain_of_notMem_range A _ hx, hj, ← hV, zero_sub, neg_neg]

#print axioms principalPointDivisor_eq_reciprocalRegularDivisors
#print axioms regularPrincipalPointDivisor_coeff_one_of_maximalIdeal

end
end Mumford.Betti
