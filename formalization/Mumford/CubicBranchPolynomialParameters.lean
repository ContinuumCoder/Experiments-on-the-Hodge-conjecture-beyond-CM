import Mumford.CubicBranchConfiguration
import Mathlib.Analysis.Complex.Basic

/-! Polynomial expressions for the interpolated branch rows with the
node differences inverted. -/

namespace Mumford.CubicPlaneConfiguration

open Filter Mumford.Cubic
open scoped Topology

noncomputable section

set_option maxHeartbeats 1400000

def branchRowsWithInverses {R : Type*} [CommRing R]
    (p : IncidenceIndex → R) (d : Fin 4 → Fin 4 → R) (i j : Fin 4) : R :=
  ∏ k ∈ Finset.univ.erase j, d j k * (p (.inr i) - p (.inl k))

theorem branchRowsWithInverses_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : IncidenceIndex → R) (d : Fin 4 → Fin 4 → R) (i j : Fin 4) :
    f (branchRowsWithInverses p d i j) =
      branchRowsWithInverses (f ∘ p) (fun j k => f (d j k)) i j := by
  simp [branchRowsWithInverses]

theorem branchPlaneRows_eq_withInverses {K : Type*} [Field K] (p : IncidenceIndex → K) (i j : Fin 4) :
    (branchPlaneRows p).entries i j =
      branchRowsWithInverses p (fun j k => (p (.inl j) - p (.inl k))⁻¹) i j := by
  change Polynomial.evalRingHom (p (.inr i)) (Lagrange.basis Finset.univ (p ∘ Sum.inl) j) = _
  rw [Lagrange.basis, map_prod]
  simp [Lagrange.basisDivisor, branchRowsWithInverses]

theorem branchPlaneRows_entry_continuousAt (p : IncidenceIndex → ℂ)
    (hp : Function.Injective (p ∘ Sum.inl)) (i j : Fin 4) :
    ContinuousAt (fun p : IncidenceIndex → ℂ => (branchPlaneRows p).entries i j) p := by
  simp only [branchPlaneRows_eq_withInverses, branchRowsWithInverses]
  refine tendsto_finsetProd (f := fun k (q : IncidenceIndex → ℂ) =>
    (q (.inl j) - q (.inl k))⁻¹ * (q (.inr i) - q (.inl k))) (Finset.univ.erase j) ?_
  intro k hk
  have hn : p (.inl j) - p (.inl k) ≠ 0 :=
    sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hk) (hp h).symm)
  have hc (i : IncidenceIndex) : Continuous (fun q : IncidenceIndex → ℂ => q i) := continuous_apply i
  exact (((hc (.inl j)).sub (hc (.inl k))).continuousAt.inv₀ hn).mul
    (((hc (.inr i)).sub (hc (.inl k))).continuousAt)

/-- Every interpolation coefficient in the last four rows is nonzero
when the eight original branch points are distinct. -/
theorem branchPlaneRows_entry_ne_zero {K : Type*} [Field K]
    (p : IncidenceIndex → K) (hp : Function.Injective p) (i j : Fin 4) :
    (branchPlaneRows p).entries i j ≠ 0 := by
  rw [branchPlaneRows_eq_withInverses, branchRowsWithInverses]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr fun h =>
    (Finset.ne_of_mem_erase hk) ((Sum.inl_injective (hp h)).symm)))
    (sub_ne_zero.mpr fun h => nomatch hp h)

/-- Distinct branch points already give the three pivot conditions
needed for the two-section projective equations. -/
theorem branchPlaneRows_chart_pivots {K : Type*} [Field K]
    (p : IncidenceIndex → K) (hp : Function.Injective p) (gamma : K) :
    (branchPlaneRows p).entries 0 2 ≠ 0 ∧ (branchPlaneRows p).entries 1 2 ≠ 0 ∧
      (coefficients (branchPlaneRows p) gamma).a5Base ≠ 0 := by
  let L := (branchPlaneRows p).entries
  let a (i : Fin 4) := p (.inl i)
  let b (i : Fin 4) := p (.inr i)
  let W (i : Fin 4) := (b i - a 1) * (b i - a 3)
  let u := (a 0 - a 1)⁻¹ * (a 0 - a 2)⁻¹ * (a 0 - a 3)⁻¹
  let v := (a 2 - a 0)⁻¹ * (a 2 - a 1)⁻¹ * (a 2 - a 3)⁻¹
  have haa {i j : Fin 4} (h : i ≠ j) : a i - a j ≠ 0 :=
    sub_ne_zero.mpr fun e => h (Sum.inl_injective (hp e))
  have hab (i j : Fin 4) : b i - a j ≠ 0 := sub_ne_zero.mpr fun e => nomatch hp e
  have hbb {i j : Fin 4} (h : i ≠ j) : b i - b j ≠ 0 :=
    sub_ne_zero.mpr fun e => h (Sum.inr_injective (hp e))
  have h₀ (i : Fin 4) : L i 0 = u * W i * (b i - a 2) := by
    change (branchPlaneRows p).entries i 0 = _
    rw [branchPlaneRows_eq_withInverses,branchRowsWithInverses,
      show (Finset.univ.erase (0 : Fin 4)) = {1,2,3} by decide]
    simp [Finset.prod_insert,u,W,a,b]
    ring
  have h₂ (i : Fin 4) : L i 2 = v * W i * (b i - a 0) := by
    change (branchPlaneRows p).entries i 2 = _
    rw [branchPlaneRows_eq_withInverses,branchRowsWithInverses,
      show (Finset.univ.erase (2 : Fin 4)) = {0,1,3} by decide]
    simp [Finset.prod_insert,v,W,a,b]
    ring
  have hdet : L 0 0 * L 1 2 - L 0 2 * L 1 0 ≠ 0 := by
    rw [h₀,h₀,h₂,h₂]
    have he : u * W 0 * (b 0 - a 2) * (v * W 1 * (b 1 - a 0)) -
        v * W 0 * (b 0 - a 0) * (u * W 1 * (b 1 - a 2)) =
        (u * v * (W 0 * W 1)) * ((a 2 - a 0) * (b 0 - b 1)) := by ring
    rw [he]
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (haa (by decide))) (inv_ne_zero (haa (by decide))))
      (inv_ne_zero (haa (by decide)))
    have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (haa (by decide))) (inv_ne_zero (haa (by decide))))
      (inv_ne_zero (haa (by decide)))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv)
      (mul_ne_zero (mul_ne_zero (hab 0 1) (hab 0 3)) (mul_ne_zero (hab 1 1) (hab 1 3))))
      (mul_ne_zero (haa (by decide)) (hbb (by decide)))
  have hP₀ := branchPlaneRows_entry_ne_zero p hp 0 2
  have hP₁ := branchPlaneRows_entry_ne_zero p hp 1 2
  refine ⟨hP₀,hP₁,?_⟩
  intro hA
  apply hdet
  change L 0 0 + L 0 2 * -(L 1 0 / L 1 2) = 0 at hA
  have h := congrArg (fun z : K => z * L 1 2) hA
  linear_combination h + L 0 2 * (div_mul_cancel₀ (L 1 0) hP₁)

#print axioms branchPlaneRows_eq_withInverses
#print axioms branchPlaneRows_entry_continuousAt
#print axioms branchPlaneRows_chart_pivots

end

end Mumford.CubicPlaneConfiguration
