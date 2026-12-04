import MumfordUpstream.CyclicPeriodBettiAlgebraicEigenBounds
import MumfordUpstream.CyclicPeriodPrimitiveBettiRank
import MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage

/-! The actual degree-one Betti groups of the compact period curves
have primitive eigenspaces of dimension at most six. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
open MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable [Fact (Irreducible (coverPolynomial b p))]
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

local notation "B" => compactPeriodBettiH1 b p hp
local notation "P" => (compactPeriodVariety b p hp).pureBettiSubspace 1 0
local notation "Q" => (compactPeriodVariety b p hp).pureBettiSubspace 0 1
local notation "E" => compactPeriodDeckEigenspace b p hp ζ hζ

theorem compactAlgebraicBettiF1Eigen_eq_holomorphic (c : ℂ) :
    compactAlgebraicBettiF1Eigen b p hp ζ hζ c =
      (compactPeriodVariety b p hp).pureBettiSubspace 1 0 ⊓
        compactPeriodDeckEigenspace b p hp ζ hζ c := by
  have h := integralProjectiveBetti_H1_algebraicFilteredImage_eq_pure (compactPeriodVariety b p hp)
  rw [compactAlgebraicBettiF1Eigen, closedPeriodToBetti_range]
  exact congrArg (fun H => H ⊓ compactPeriodDeckEigenspace b p hp ζ hζ c) h

theorem compactPeriodBetti_primitive_hodge_rank_bounds
    (hζprim : IsPrimitiveRoot ζ b.coverDegree) :
    Module.finrank ℂ (P ⊓ E ζ⁻¹ : Submodule ℂ B) ≤ 1 ∧
    Module.finrank ℂ (P ⊓ E ζ : Submodule ℂ B) ≤ 5 := by
  have hPower : ζ ^ (b.coverDegree - 1) = ζ⁻¹ := by
    have hz : ζ ≠ 0 := by
      intro he
      simp [he, b.coverDegree_ne_zero] at hζ
    calc
      ζ ^ (b.coverDegree - 1) = (ζ ^ (b.coverDegree - 1) * ζ) * ζ⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hz, mul_one]
      _ = ζ⁻¹ := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero),
          hζ, one_mul]
  obtain ⟨h₁, h₅⟩ := compactAlgebraicBettiF1Eigen_primitive_rank_bounds b p hp ζ hζ hζprim
  rw [hPower, compactAlgebraicBettiF1Eigen_eq_holomorphic] at h₁
  rw [compactAlgebraicBettiF1Eigen_eq_holomorphic] at h₅
  exact ⟨h₁,h₅⟩

/-- Both primitive complex characters in the native compact Betti
cohomology have dimension at most six. -/
theorem compactPeriodBetti_primitive_character_rank_bounds
    (hζprim : IsPrimitiveRoot ζ b.coverDegree) :
    Module.finrank ℂ (compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹) ≤ 6 ∧
      Module.finrank ℂ (compactPeriodDeckEigenspace b p hp ζ hζ ζ) ≤ 6 := by
  obtain ⟨h₁,h₅⟩ := compactPeriodBetti_primitive_hodge_rank_bounds b p hp ζ hζ hζprim
  exact compactPeriod_primitive_deck_eigen_finrank_le_six b p hp ζ hζ h₁ h₅

/-- On a compact member with primitive Betti rank six, the inverse
character has holomorphic dimension one and antiholomorphic dimension five. -/
theorem compactPeriodBetti_inverse_hodge_finranks (hζprim : IsPrimitiveRoot ζ b.coverDegree)
    (hSix : Module.finrank ℂ (compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹) = 6) :
    Module.finrank ℂ (P ⊓ E ζ⁻¹ : Submodule ℂ B) = 1 ∧
    Module.finrank ℂ (Q ⊓ E ζ⁻¹ : Submodule ℂ B) = 5 := by
  have hNorm := Complex.norm_eq_one_of_pow_eq_one hζ b.coverDegree_ne_zero
  have hStar : star ζ = ζ⁻¹ := by
    have hZ : ζ ≠ 0 := by
      intro hz
      simp [hz] at hNorm
    rw [← one_div, eq_div_iff hZ, mul_comm]
    simpa [hNorm] using Complex.mul_conj' ζ
  have hStarInv : star (ζ⁻¹) = ζ := by
    rw [← hStar, star_star]
  obtain ⟨h₁,h₅⟩ := compactPeriodBetti_primitive_hodge_rank_bounds b p hp ζ hζ hζprim
  have hsum := compactPeriod_deck_eigen_finrank b p hp ζ hζ ζ⁻¹
  rw [hSix, hStarInv] at hsum
  change 6 = Module.finrank ℂ (P ⊓ E ζ⁻¹ : Submodule ℂ B) +
    Module.finrank ℂ (P ⊓ E ζ : Submodule ℂ B) at hsum
  have hAnti := compactPeriod_antiholomorphic_eigen_finrank b p hp ζ hζ ζ⁻¹
  rw [hStarInv] at hAnti
  change Module.finrank ℂ (Q ⊓ E ζ⁻¹ : Submodule ℂ B) =
    Module.finrank ℂ (P ⊓ E ζ : Submodule ℂ B) at hAnti
  omega

#print axioms compactPeriodBetti_primitive_character_rank_bounds
#print axioms compactPeriodBetti_inverse_hodge_finranks

end

end MumfordUpstream.CyclicPeriodCompactCurve
