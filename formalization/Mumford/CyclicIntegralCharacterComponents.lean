import Mumford.CyclicPeriodDeck
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The actual deck-character components of an integral element remain integral. -/

namespace Mumford.CyclicIntegralCharacterComponents

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField Module
open scoped RatFunc

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev E := CurveField b p

private def basisData : PowerBasis K (E b p) :=
  AdjoinRoot.powerBasis' (monic_X_pow_sub_C _ b.coverDegree_ne_zero : (coverPolynomial b p).Monic)

/-- The powers of the covering coordinate are a basis over the rational function field. -/
def characterBasis : Basis (Fin b.coverDegree) K (E b p) :=
  (basisData b p).basis.reindex (finCongr (show (basisData b p).dim = b.coverDegree by
    apply natDegree_X_pow_sub_C))

theorem characterBasis_apply (j : Fin b.coverDegree) :
    characterBasis b p j = coveringCoordinate b p ^ (j : ℕ) := by
  rw [characterBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / b.coverDegree)

private theorem root_primitive : IsPrimitiveRoot (root b) b.coverDegree :=
  Complex.isPrimitiveRoot_exp b.coverDegree b.coverDegree_ne_zero

private def ζ : K := algebraMap ℂ K (root b)

private theorem ζ_primitive : IsPrimitiveRoot (ζ b) b.coverDegree :=
  (root_primitive b).map_of_injective (algebraMap ℂ K).injective

private def T : End K (E b p) := (deck b p (ζ b) (ζ_primitive b).pow_eq_one).toLinearMap

private def χ (j : Fin b.coverDegree) : K := ζ b ^ (j : ℕ)

private theorem χ_pow (j : Fin b.coverDegree) : χ b j ^ b.coverDegree = 1 := by
  rw [χ, ← pow_mul, Nat.mul_comm, pow_mul, (ζ_primitive b).pow_eq_one, one_pow]

private theorem χ_ne_zero (j : Fin b.coverDegree) : χ b j ≠ 0 :=
  pow_ne_zero _ ((ζ_primitive b).ne_zero b.coverDegree_ne_zero)

private theorem T_on_basis (k : Fin b.coverDegree) : T b p (characterBasis b p k) =
    χ b k • characterBasis b p k := by
  rw [characterBasis_apply]
  change deck b p (ζ b) (ζ_primitive b).pow_eq_one (coveringCoordinate b p ^ (k : ℕ)) = _
  rw [map_pow, deck_coveringCoordinate, mul_pow, Algebra.smul_def, χ, map_pow]

private theorem pow_T_on_basis (k : Fin b.coverDegree) (r : ℕ) :
    (T b p ^ r) (characterBasis b p k) = (χ b k)^r • characterBasis b p k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', End.mul_apply, ih, map_smul, T_on_basis, smul_smul, ← pow_succ]

private def proj (j : Fin b.coverDegree) : End K (E b p) :=
  (b.coverDegree : K)⁻¹ • ∑ r ∈ Finset.range b.coverDegree, (χ b j)⁻¹^r • T b p ^ r

private theorem geomSum (j k : Fin b.coverDegree) :
    (b.coverDegree : K)⁻¹ * (∑ r ∈ Finset.range b.coverDegree, ((χ b j)⁻¹ * χ b k)^r) =
      if k = j then 1 else 0 := by
  have hn : (b.coverDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  split_ifs with h
  · subst k
    simp [χ_ne_zero, hn]
  · let q := (χ b j)⁻¹ * χ b k
    have hχ : χ b k ≠ χ b j := fun he => h (Fin.ext ((ζ_primitive b).pow_inj k.isLt j.isLt he))
    have hq : q ≠ 1 := by
      intro he
      apply hχ
      have hh := congrArg (χ b j * ·) he
      simpa [q, ← mul_assoc, χ_ne_zero] using hh
    have hN : q ^ b.coverDegree = 1 := by
      simp [q, mul_pow, inv_pow, χ_pow]
    have hs : (∑ r ∈ Finset.range b.coverDegree, q^r) = 0 := by
      have hh := geom_sum_mul q b.coverDegree
      rw [hN, sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hq)
    change _ * (∑ r ∈ Finset.range b.coverDegree, q^r) = 0
    rw [hs, mul_zero]

private theorem proj_on_basis (j k : Fin b.coverDegree) :
    proj b p j (characterBasis b p k) = if k = j then characterBasis b p k else 0 := by
  simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply, pow_T_on_basis,
    smul_smul, ← mul_pow, ← Finset.sum_smul]
  split_ifs <;> simp_all [geomSum]

private theorem proj_apply (j : Fin b.coverDegree) (x : E b p) :
    proj b p j x = (characterBasis b p).repr x j • characterBasis b p j := by
  conv_lhs => rw [← (characterBasis b p).sum_repr x]
  rw [map_sum]
  simp only [map_smul, proj_on_basis]
  rw [Finset.sum_eq_single j]
  · simp
  · simp +contextual
  · simp

private theorem constant_from_K_integral (a : ℂ) : IsIntegral R
    (algebraMap K (E b p) (algebraMap ℂ K a)) := by
  rw [← IsScalarTower.algebraMap_apply ℂ K (E b p), IsScalarTower.algebraMap_apply ℂ R (E b p)]
  exact isIntegral_algebraMap

private theorem T_integral (x : E b p) (hx : IsIntegral R x) :
    IsIntegral R (T b p x) :=
  hx.map ((deck b p (ζ b) (ζ_primitive b).pow_eq_one).toAlgHom.restrictScalars R)

private theorem pow_T_integral (x : E b p) (hx : IsIntegral R x) (r : ℕ) :
    IsIntegral R ((T b p ^ r) x) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', End.mul_apply]
    exact T_integral b p _ ih

/-- Each component in the actual power basis is an integral element. -/
theorem character_component_integral (j : Fin b.coverDegree) (x : E b p) (hx : IsIntegral R x) :
    IsIntegral R ((characterBasis b p).repr x j • coveringCoordinate b p ^ (j : ℕ)) := by
  rw [← characterBasis_apply, ← proj_apply]
  simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [Algebra.smul_def]
  apply IsIntegral.mul
  · have hh : (b.coverDegree : K)⁻¹ = algebraMap ℂ K ((b.coverDegree : ℂ)⁻¹) := by simp
    rw [hh]
    exact constant_from_K_integral b p _
  · apply IsIntegral.sum
    intro r _
    rw [Algebra.smul_def]
    apply IsIntegral.mul
    · have hconst : (χ b j)⁻¹^r = algebraMap ℂ K (((root b)^ (j : ℕ))⁻¹^r) := by simp [χ, ζ]
      rw [hconst]
      exact constant_from_K_integral b p _
    · exact pow_T_integral b p x hx r

#print axioms character_component_integral

end

end Mumford.CyclicIntegralCharacterComponents
