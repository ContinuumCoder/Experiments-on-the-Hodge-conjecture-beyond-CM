import Mumford.CubicBranchPolynomialParameters
import Mumford.GaussianCubicInfinityChart

/-! The original coordinate change at infinity is valid for every
configuration of eight distinct branch points. -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic Mumford.GaussianCubicInfinityChart

noncomputable section

variable {K : Type} [Field K]

theorem branchPlaneRows_determinantRatio_ne_zero (p : IncidenceIndex → K)
    (hp : Function.Injective p) : determinantRatio (branchPlaneRows p) ≠ 0 := by
  let L := (branchPlaneRows p).entries
  let a (i : Fin 4) := p (.inl i)
  let b (i : Fin 4) := p (.inr i)
  let W (i : Fin 4) := (b i - a 0) * (b i - a 1)
  let u := (a 3 - a 0)⁻¹ * (a 3 - a 1)⁻¹ * (a 3 - a 2)⁻¹
  let v := (a 2 - a 0)⁻¹ * (a 2 - a 1)⁻¹ * (a 2 - a 3)⁻¹
  have haa {i j : Fin 4} (h : i ≠ j) : a i - a j ≠ 0 :=
    sub_ne_zero.mpr fun e => h (Sum.inl_injective (hp e))
  have hab (i j : Fin 4) : b i - a j ≠ 0 := sub_ne_zero.mpr fun e => nomatch hp e
  have hbb {i j : Fin 4} (h : i ≠ j) : b i - b j ≠ 0 :=
    sub_ne_zero.mpr fun e => h (Sum.inr_injective (hp e))
  have h₃ (i : Fin 4) : L i 3 = u * W i * (b i - a 2) := by
    change (branchPlaneRows p).entries i 3 = _
    rw [branchPlaneRows_eq_withInverses,branchRowsWithInverses,
      show (Finset.univ.erase (3 : Fin 4)) = {0,1,2} by decide]
    simp [Finset.prod_insert,u,W,a,b]
    ring
  have h₂ (i : Fin 4) : L i 2 = v * W i * (b i - a 3) := by
    change (branchPlaneRows p).entries i 2 = _
    rw [branchPlaneRows_eq_withInverses,branchRowsWithInverses,
      show (Finset.univ.erase (2 : Fin 4)) = {0,1,3} by decide]
    simp [Finset.prod_insert,v,W,a,b]
    ring
  have hMinor : L 0 3 * L 1 2 - L 0 2 * L 1 3 ≠ 0 := by
    rw [h₃,h₃,h₂,h₂]
    have he : u * W 0 * (b 0 - a 2) * (v * W 1 * (b 1 - a 3)) -
        v * W 0 * (b 0 - a 3) * (u * W 1 * (b 1 - a 2)) =
        (u * v * (W 0 * W 1)) * ((a 2 - a 3) * (b 0 - b 1)) := by ring
    rw [he]
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (haa (by decide))) (inv_ne_zero (haa (by decide))))
      (inv_ne_zero (haa (by decide)))
    have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (haa (by decide))) (inv_ne_zero (haa (by decide))))
      (inv_ne_zero (haa (by decide)))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv)
      (mul_ne_zero (mul_ne_zero (hab 0 0) (hab 0 1)) (mul_ne_zero (hab 1 0) (hab 1 1))))
      (mul_ne_zero (haa (by decide)) (hbb (by decide)))
  intro h
  change L 0 3 / L 0 2 - L 1 3 / L 1 2 = 0 at h
  have hn₀ := branchPlaneRows_entry_ne_zero p hp 0 2
  have hn₁ := branchPlaneRows_entry_ne_zero p hp 1 2
  apply hMinor
  exact sub_eq_zero.mpr (((div_eq_div_iff hn₀ hn₁).mp (sub_eq_zero.mp h)).trans (mul_comm _ _))

#print axioms branchPlaneRows_determinantRatio_ne_zero

end
end Mumford.CubicPlaneConfiguration
