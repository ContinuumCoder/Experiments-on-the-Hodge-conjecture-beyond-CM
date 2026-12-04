import MumfordUpstream.CyclicPeriodHodge
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The two Hodge summands of the primitive characters in the original
complex Betti cohomology of the compact period curves. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField Module
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BettiConjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OneSpanning.CM.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

private theorem eigenspace_finrank_split {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P Q : Submodule ℂ V) (hPQ : IsCompl P Q) (T : End ℂ V) (c : ℂ)
    (hP : ∀ x ∈ P, T x ∈ P) (hQ : ∀ x ∈ Q, T x ∈ Q) :
    let E : Submodule ℂ V := (T - c • LinearMap.id).ker
    finrank ℂ E = finrank ℂ (P ⊓ E : Submodule ℂ V) + finrank ℂ (Q ⊓ E : Submodule ℂ V) := by
  let E := (T - c • LinearMap.id).ker
  have hSum : (P ⊓ E) ⊔ (Q ⊓ E) = E := by
    apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := (Submodule.mem_sup.mp
      (show x ∈ P ⊔ Q from hPQ.sup_eq_top ▸ Submodule.mem_top))
    have hz : (T u - c • u) + (T v - c • v) = 0 := by
      change T (u + v) - c • (u + v) = 0 at hx
      rwa [← add_sub_add_comm, ← map_add, ← smul_add]
    have hUP : T u - c • u ∈ P := P.sub_mem (hP u hu) (P.smul_mem c hu)
    have hVQ : T v - c • v ∈ Q := Q.sub_mem (hQ v hv) (Q.smul_mem c hv)
    have hUQ : T u - c • u ∈ Q :=
      (eq_neg_iff_add_eq_zero.mpr hz).symm ▸ Q.neg_mem hVQ
    have hu₀ := Submodule.disjoint_def.mp hPQ.disjoint _ hUP hUQ
    have hv₀ : T v - c • v = 0 := by simpa only [hu₀, zero_add] using hz
    exact Submodule.mem_sup.mpr ⟨u, ⟨hu, hu₀⟩, v, ⟨hv, hv₀⟩, rfl⟩
  have hDisj : Disjoint (P ⊓ E) (Q ⊓ E) := hPQ.disjoint.mono inf_le_left inf_le_left
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ E) (Q ⊓ E)
  rwa [hSum, hDisj.eq_bot, finrank_bot, add_zero] at hDim

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := compactPeriodVariety b p hp
private abbrev D := (compactPeriodDeckOver b p hp ζ hζ).hom
private abbrev S := (compactPeriodBettiH1Deck b p hp ζ hζ).hom.hom
private abbrev periodHolomorphic : Submodule ℂ (compactPeriodBettiH1 b p hp) :=
  (V b p hp).pureBettiSubspace 1 0
private abbrev periodAntiholomorphic : Submodule ℂ (compactPeriodBettiH1 b p hp) :=
  (V b p hp).pureBettiSubspace 0 1
private abbrev periodConjugation : compactPeriodBettiH1 b p hp →ₛₗ[starRingEnd ℂ] compactPeriodBettiH1 b p hp :=
  conjugateBettiH1 (V b p hp)

/-- A character space for the pullback of the native covering automorphism. -/
def compactPeriodDeckEigenspace (c : ℂ) : Submodule ℂ (compactPeriodBettiH1 b p hp) :=
  (S b p hp ζ hζ - c • LinearMap.id).ker

private theorem compactPeriodConjugation_commutes (x : compactPeriodBettiH1 b p hp) :
    S b p hp ζ hζ (periodConjugation b p hp x) = periodConjugation b p hp (S b p hp ζ hζ x) := by
  let X := V b p hp
  let e := bettiComplexificationEquiv X 1
  let R : End ℚ (X.rationalCohomology 1) := (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 (D b p hp ζ hζ)).hom
  have he (u : Complexification (X.rationalCohomology 1)) :
      S b p hp ζ hζ (e u) = e (R.baseChange ℂ u) :=
    (complexification_pullback (V := X) (W := X) (D b p hp ζ hζ) 1 u).symm
  have hJ (u : Complexification (X.rationalCohomology 1)) :
      periodConjugation b p hp (e u) = e (coefficientConjugation _ u) :=
    (complexification_conjugation X u).symm
  obtain ⟨u, rfl⟩ := e.surjective x
  rw [hJ, he, he, hJ]
  exact congrArg e (baseChange_coefficientConjugation R u)

private theorem compactPeriodConjugation_involutive : Function.Involutive (conjugateBettiH1 (V b p hp)) := by
  let X := V b p hp
  let e := bettiComplexificationEquiv X 1
  have hJ (u : Complexification (X.rationalCohomology 1)) :
      conjugateBettiH1 X (e u) = e (coefficientConjugation _ u) :=
    (complexification_conjugation X u).symm
  intro x
  obtain ⟨u, rfl⟩ := e.surjective x
  rw [hJ, hJ, coefficientConjugation_involutive]

local notation "E" => compactPeriodDeckEigenspace b p hp ζ hζ
local notation "P" => periodHolomorphic b p hp
local notation "Q" => periodAntiholomorphic b p hp
local notation "J" => periodConjugation b p hp

private theorem conjugation_mem_character {c : ℂ} {x : compactPeriodBettiH1 b p hp} (hx : x ∈ E c) : J x ∈ E (star c) := by
  change S b p hp ζ hζ x - c • x = 0 at hx
  change S b p hp ζ hζ (J x) - star c • J x = 0
  rw [compactPeriodConjugation_commutes, sub_eq_zero.mp hx, map_smulₛₗ]
  exact sub_self _

/-- Complex conjugation identifies the antiholomorphic character space
with the holomorphic space of the conjugate character. -/
theorem compactPeriod_antiholomorphic_eigen_finrank (c : ℂ) :
    finrank ℂ (Q ⊓ E c : Submodule ℂ (compactPeriodBettiH1 b p hp)) =
      finrank ℂ (P ⊓ E (star c) : Submodule ℂ (compactPeriodBettiH1 b p hp)) := by
  let Qc := Q ⊓ E c
  let Pc := P ⊓ E (star c)
  let f : Qc ≃+ Pc :=
    { toFun := fun x => ⟨J x.val, conjugateBettiH1_antiholomorphic _ _ x.property.1,
        conjugation_mem_character b p hp ζ hζ x.property.2⟩
      invFun := fun x => ⟨J x.val, conjugateBettiH1_holomorphic _ _ x.property.1,
        by
          have hx := conjugation_mem_character b p hp ζ hζ x.property.2
          rw [star_star] at hx
          exact hx⟩
      left_inv := fun x => Subtype.ext (compactPeriodConjugation_involutive b p hp x.val)
      right_inv := fun x => Subtype.ext (compactPeriodConjugation_involutive b p hp x.val)
      map_add' := fun x y => Subtype.ext (map_add J x.val y.val) }
  have h := lift_rank_eq_of_equiv_equiv (starRingEnd ℂ) f Complex.conjAe.bijective
    (fun a x => Subtype.ext (map_smulₛₗ J a x.val))
  unfold Module.finrank
  simpa only [Cardinal.toNat_lift] using congrArg Cardinal.toNat h

/-- The rank of a complex deck character is the sum of the ranks of
that character and its conjugate in the actual holomorphic Betti piece. -/
theorem compactPeriod_deck_eigen_finrank (c : ℂ) :
    finrank ℂ (E c) = finrank ℂ (P ⊓ E c : Submodule ℂ (compactPeriodBettiH1 b p hp)) +
      finrank ℂ (P ⊓ E (star c) : Submodule ℂ (compactPeriodBettiH1 b p hp)) := by
  let X := V b p hp
  let e := bettiComplexificationEquiv X 1
  let : FiniteDimensional ℚ (X.rationalCohomology 1) := rationalCohomology_finiteDimensional X 1
  let : FiniteDimensional ℂ (compactPeriodBettiH1 b p hp) := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hPQ : IsCompl P Q := ⟨pureBetti_one_disjoint X, codisjoint_iff.mpr (pureBetti_one_sup_top X)⟩
  have hP (x : compactPeriodBettiH1 b p hp) (hx : x ∈ P) : S b p hp ζ hζ x ∈ P :=
    complexBettiPullback_mem_pureBettiSubspace (V := X) (W := X) (D b p hp ζ hζ) 1 0 hx
  have hQ (x : compactPeriodBettiH1 b p hp) (hx : x ∈ Q) : S b p hp ζ hζ x ∈ Q :=
    complexBettiPullback_mem_pureBettiSubspace (V := X) (W := X) (D b p hp ζ hζ) 0 1 hx
  have h := eigenspace_finrank_split P Q hPQ (S b p hp ζ hζ) c hP hQ
  exact h.trans (congrArg (finrank ℂ (P ⊓ E c : Submodule ℂ (compactPeriodBettiH1 b p hp)) + ·)
    (compactPeriod_antiholomorphic_eigen_finrank b p hp ζ hζ c))

include hζ in
private theorem root_conjugate_eq_inv : star ζ = ζ⁻¹ := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hζ b.coverDegree_ne_zero
  have h0 : ζ ≠ 0 := by
    intro hz
    simp [hz] at hn
  rw [← one_div, eq_div_iff h0, mul_comm]
  have he : ζ * star ζ = (‖ζ‖ : ℂ) ^ 2 := Complex.mul_conj' ζ
  simpa [hn] using he

/-- The `1,5` bounds on the holomorphic characters give the bound six on
both primitive complex eigenspaces, for each of the compact period curves. -/
theorem compactPeriod_primitive_deck_eigen_finrank_le_six
    (hInverse : finrank ℂ (P ⊓ E ζ⁻¹ : Submodule ℂ (compactPeriodBettiH1 b p hp)) ≤ 1)
    (hDirect : finrank ℂ (P ⊓ E ζ : Submodule ℂ (compactPeriodBettiH1 b p hp)) ≤ 5) :
    finrank ℂ (E ζ⁻¹) ≤ 6 ∧ finrank ℂ (E ζ) ≤ 6 := by
  have h := root_conjugate_eq_inv b ζ hζ
  have hi : star ζ⁻¹ = ζ := by rw [← h, star_star]
  constructor
  · rw [compactPeriod_deck_eigen_finrank, hi]
    exact Nat.add_le_add hInverse hDirect
  · rw [compactPeriod_deck_eigen_finrank, h]
    exact Nat.add_le_add hDirect hInverse

#print axioms compactPeriod_antiholomorphic_eigen_finrank
#print axioms compactPeriod_deck_eigen_finrank
#print axioms compactPeriod_primitive_deck_eigen_finrank_le_six

end

end MumfordUpstream.CyclicPeriodCompactCurve
