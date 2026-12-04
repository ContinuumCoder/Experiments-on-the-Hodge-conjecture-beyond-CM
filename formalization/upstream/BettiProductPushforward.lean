import MumfordUpstream.BettiProductPairing
import MumfordUpstream.BettiKunnethTests

/-! # Pushforward of an exterior cup along a product morphism -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev castDegree (Z : TopCat.{0}) {p q : ℕ} (h : p = q) :=
  cohomologyCast (TopCat.toSSet.obj Z) (ModuleCat.of ℚ ℚ) h

private theorem castDegree_injective (Z : TopCat.{0}) {p q : ℕ} (h : p = q) :
    Function.Injective (castDegree Z h) := by
  cases h
  exact fun _ _ hx => hx

private theorem pairing_second_cast (P : Variety) (p : ℕ) {q q' : ℕ} (h : q = q')
    (hP : p + q = 2 * P.complexDimension) (hP' : p + q' = 2 * P.complexDimension)
    (a : P.rationalCohomology p) (b : P.rationalCohomology q) :
    pairing P p q' hP' a (castDegree (TopCat.of P.analyticSpace) h b) = pairing P p q hP a b := by
  cases h
  rfl

private theorem pullback_cast {X Y : Variety} (f : X.toOver ⟶ Y.toOver) {p q : ℕ} (h : p = q)
    (b : Y.rationalCohomology p) :
    pullback f q (castDegree (TopCat.of Y.analyticSpace) h b) =
      castDegree (TopCat.of X.analyticSpace) h (pullback f p b) := by
  cases h
  rfl

private theorem pairing_externalCup_eq_zero {X Y P : Variety} (first : P.toOver ⟶ X.toOver)
    (second : P.toOver ⟶ Y.toOver)
    (hP : P.complexDimension = X.complexDimension + Y.complexDimension)
    (p q r s : ℕ) (hc : (p + q) + (r + s) = 2 * P.complexDimension)
    (hX : p + r ≠ 2 * X.complexDimension)
    (a : X.rationalCohomology p) (b : Y.rationalCohomology q)
    (c : X.rationalCohomology r) (d : Y.rationalCohomology s) :
    pairing P (p + q) (r + s) hc
      (externalCup (pointsMap first) (pointsMap second) p q (a ⊗ₜ[ℚ] b))
      (externalCup (pointsMap first) (pointsMap second) r s (c ⊗ₜ[ℚ] d)) = 0 := by
  have hCup := cup_external_mul_external (pointsMap first) (pointsMap second) p q r s a b c d
  have hTensor : singularCohomologyCup (TopCat.of X.analyticSpace) p r a c ⊗ₜ[ℚ]
      singularCohomologyCup (TopCat.of Y.analyticSpace) q s b d = 0 := by
    rcases lt_or_gt_of_ne hX with hlt | hgt
    · let : Subsingleton (Y.rationalCohomology (q + s)) := ModuleCat.subsingleton_of_isZero
        (Y.singularCohomology_isZero_above_dimension (q + s) (by omega))
      have hz : singularCohomologyCup (TopCat.of Y.analyticSpace) q s b d = 0 :=
        Subsingleton.elim (α := Y.rationalCohomology (q + s)) _ _
      rw [hz, TensorProduct.tmul_zero]
    · let : Subsingleton (X.rationalCohomology (p + r)) := ModuleCat.subsingleton_of_isZero
        (X.singularCohomology_isZero_above_dimension (p + r) hgt)
      have hz : singularCohomologyCup (TopCat.of X.analyticSpace) p r a c = 0 :=
        Subsingleton.elim (α := X.rationalCohomology (p + r)) _ _
      rw [hz, TensorProduct.zero_tmul]
  rw [hTensor, map_zero, smul_zero] at hCup
  have he := (castDegree_injective (TopCat.of P.analyticSpace) (add_add_add_comm p q r s))
    (hCup.trans (map_zero _).symm)
  rw [pairing_eq_evaluate_cup, he, map_zero, LinearMap.zero_apply]

/-- Pullback along a product morphism applies the two pullbacks to an
actual exterior pure tensor. -/
theorem pullback_externalCup_distributes {X₁ X₂ X Y₁ Y₂ Y : Variety}
    (x₁ : X.toOver ⟶ X₁.toOver) (x₂ : X.toOver ⟶ X₂.toOver)
    (y₁ : Y.toOver ⟶ Y₁.toOver) (y₂ : Y.toOver ⟶ Y₂.toOver)
    (f₁ : X₁.toOver ⟶ Y₁.toOver) (f₂ : X₂.toOver ⟶ Y₂.toOver) (f : X.toOver ⟶ Y.toOver)
    (hf₁ : f ≫ y₁ = x₁ ≫ f₁) (hf₂ : f ≫ y₂ = x₂ ≫ f₂)
    (p q : ℕ) (a : Y₁.rationalCohomology p) (b : Y₂.rationalCohomology q) :
    pullback f (p + q) (externalCup (pointsMap y₁) (pointsMap y₂) p q (a ⊗ₜ[ℚ] b)) =
      externalCup (pointsMap x₁) (pointsMap x₂) p q (pullback f₁ p a ⊗ₜ[ℚ] pullback f₂ q b) := by
  let M := ModuleCat.of ℚ ℚ
  let F := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor
  have h₁ : pointsMap f ≫ pointsMap y₁ = pointsMap x₁ ≫ pointsMap f₁ := by
    exact ((F.map_comp f y₁).symm.trans (congrArg F.map hf₁)).trans (F.map_comp x₁ f₁)
  have h₂ : pointsMap f ≫ pointsMap y₂ = pointsMap x₂ ≫ pointsMap f₂ := by
    exact ((F.map_comp f y₂).symm.trans (congrArg F.map hf₂)).trans (F.map_comp x₂ f₂)
  change Functor.singularCohomologyPullback M (pointsMap f) (p + q)
    (externalCup (pointsMap y₁) (pointsMap y₂) p q (a ⊗ₜ[ℚ] b)) = _
  rw [externalCup_pullback, h₁, h₂, externalCup_tmul, externalCup_tmul,
    Functor.singularCohomologyPullback_comp, Functor.singularCohomologyPullback_comp]
  rfl

/-- Proper Betti pushforward of an exterior product is the exterior product of
the actual two pushforwards up to one nonzero rational normalization. The
constant depends only on the source and target product orientations. The
formula holds in odd degrees and the shift introduces no Koszul sign. -/
theorem exists_product_pushforward_factor {X₁ X₂ X Y₁ Y₂ Y : Variety}
    [PathConnectedSpace X₁.analyticSpace] [PathConnectedSpace X₂.analyticSpace]
    [PathConnectedSpace X.analyticSpace]
    [PathConnectedSpace Y₁.analyticSpace] [PathConnectedSpace Y₂.analyticSpace]
    [PathConnectedSpace Y.analyticSpace]
    (x₁ : X.toOver ⟶ X₁.toOver) (x₂ : X.toOver ⟶ X₂.toOver)
    (y₁ : Y.toOver ⟶ Y₁.toOver) (y₂ : Y.toOver ⟶ Y₂.toOver)
    (ex : TopCat.of (X₁.analyticSpace × X₂.analyticSpace) ≅ TopCat.of X.analyticSpace)
    (ey : TopCat.of (Y₁.analyticSpace × Y₂.analyticSpace) ≅ TopCat.of Y.analyticSpace)
    (ex₁ : ex.hom ≫ pointsMap x₁ = TopCat.prodFst (X := TopCat.of X₁.analyticSpace) (Y := TopCat.of X₂.analyticSpace))
    (ex₂ : ex.hom ≫ pointsMap x₂ = TopCat.prodSnd (X := TopCat.of X₁.analyticSpace) (Y := TopCat.of X₂.analyticSpace))
    (ey₁ : ey.hom ≫ pointsMap y₁ = TopCat.prodFst (X := TopCat.of Y₁.analyticSpace) (Y := TopCat.of Y₂.analyticSpace))
    (ey₂ : ey.hom ≫ pointsMap y₂ = TopCat.prodSnd (X := TopCat.of Y₁.analyticSpace) (Y := TopCat.of Y₂.analyticSpace))
    (hX : X.complexDimension = X₁.complexDimension + X₂.complexDimension)
    (hY : Y.complexDimension = Y₁.complexDimension + Y₂.complexDimension) :
    ∃ κ : ℚ, κ ≠ 0 ∧ ∀ (f₁ : X₁.toOver ⟶ Y₁.toOver) (f₂ : X₂.toOver ⟶ Y₂.toOver)
      (f : X.toOver ⟶ Y.toOver) (hf₁ : f ≫ y₁ = x₁ ≫ f₁) (hf₂ : f ≫ y₂ = x₂ ≫ f₂)
      (p q r s m n : ℕ) (hp : p + m = 2 * X₁.complexDimension) (hq : q + n = 2 * X₂.complexDimension)
      (hr : r + m = 2 * Y₁.complexDimension) (hs : s + n = 2 * Y₂.complexDimension)
      (a : X₁.rationalCohomology p) (b : X₂.rationalCohomology q),
      pushforward f (p + q) (r + s) (m + n) (by omega) (by omega)
        (externalCup (pointsMap x₁) (pointsMap x₂) p q (a ⊗ₜ[ℚ] b)) =
      κ • externalCup (pointsMap y₁) (pointsMap y₂) r s
        (pushforward f₁ p r m hp hr a ⊗ₜ[ℚ] pushforward f₂ q s n hq hs b) := by
  obtain ⟨κx, hκx, hx⟩ := exists_product_pairing_factor x₁ x₂ ex.hom ex₁ ex₂ hX
  obtain ⟨κy, hκy, hy⟩ := exists_product_pairing_factor y₁ y₂ ey.hom ey₁ ey₂ hY
  refine ⟨κx / κy, div_ne_zero hκx hκy, ?_⟩
  intro f₁ f₂ f hf₁ hf₂ p q r s m n hp hq hr hs a b
  let z := externalCup (pointsMap x₁) (pointsMap x₂) p q (a ⊗ₜ[ℚ] b)
  let a' := pushforward f₁ p r m hp hr a
  let b' := pushforward f₂ q s n hq hs b
  let z' := externalCup (pointsMap y₁) (pointsMap y₂) r s (a' ⊗ₜ[ℚ] b')
  have hXS : (p + q) + (m + n) = 2 * X.complexDimension := by omega
  have hYS : (r + s) + (m + n) = 2 * Y.complexDimension := by omega
  let T := pairingLinear Y (r + s) (m + n) hYS
  have hEq : T (pushforward f (p + q) (r + s) (m + n) hXS hYS z) = T ((κx / κy) • z') := by
    apply linearMap_ext_on_externalCup y₁ y₂ ey ey₁ ey₂
    intro i j hij c d
    change pairing Y (r + s) (m + n) hYS (pushforward f (p + q) (r + s) (m + n) hXS hYS z)
      (castDegree (TopCat.of Y.analyticSpace) hij
        (externalCup (pointsMap y₁) (pointsMap y₂) i j (c ⊗ₜ[ℚ] d))) = _
    simp only [T, map_smul, LinearMap.smul_apply, smul_eq_mul, pairingLinear_apply]
    rw [pairing_pushforward, pullback_cast, pullback_externalCup_distributes x₁ x₂ y₁ y₂ f₁ f₂ f hf₁ hf₂,
      pairing_second_cast X (p + q) hij (by omega) hXS, pairing_second_cast Y (r + s) hij (by omega) hYS]
    by_cases hmi : i = m
    · have hnj : j = n := by omega
      subst i
      subst j
      change pairing X (p + q) (m + n) hXS
        (externalCup (pointsMap x₁) (pointsMap x₂) p q (a ⊗ₜ[ℚ] b))
        (externalCup (pointsMap x₁) (pointsMap x₂) m n (pullback f₁ m c ⊗ₜ[ℚ] pullback f₂ n d)) =
        (κx / κy) * pairing Y (r + s) (m + n) hYS
          (externalCup (pointsMap y₁) (pointsMap y₂) r s (a' ⊗ₜ[ℚ] b'))
          (externalCup (pointsMap y₁) (pointsMap y₂) m n (c ⊗ₜ[ℚ] d))
      rw [hx p q m n hp hq, hy r s m n hr hs]
      have hpar : q % 2 = s % 2 := by omega
      have hsign : (-1 : ℚ) ^ (q * m) = (-1) ^ (s * m) := by
        rw [neg_one_pow_eq_pow_mod_two (q * m), neg_one_pow_eq_pow_mod_two (s * m),
          Nat.mul_mod q m 2, Nat.mul_mod s m 2, hpar]
      rw [hsign, ← pairing_pushforward f₁ p r m hp hr, ← pairing_pushforward f₂ q s n hq hs]
      field_simp
      <;> ring
    · have hz₁ := pairing_externalCup_eq_zero x₁ x₂ hX p q i j (by omega) (by omega)
        a b (pullback f₁ i c) (pullback f₂ j d)
      have hz₂ := pairing_externalCup_eq_zero y₁ y₂ hY r s i j (by omega) (by omega) a' b' c d
      change pairing X (p + q) (i + j) (by omega)
        (externalCup (pointsMap x₁) (pointsMap x₂) p q (a ⊗ₜ[ℚ] b))
        (externalCup (pointsMap x₁) (pointsMap x₂) i j (pullback f₁ i c ⊗ₜ[ℚ] pullback f₂ j d)) =
        (κx / κy) * pairing Y (r + s) (i + j) (by omega)
          (externalCup (pointsMap y₁) (pointsMap y₂) r s (a' ⊗ₜ[ℚ] b'))
          (externalCup (pointsMap y₁) (pointsMap y₂) i j (c ⊗ₜ[ℚ] d))
      rw [hz₁, hz₂, mul_zero]
  apply eq_of_pairing_eq Y (r + s) (m + n) hYS
  intro t
  exact DFunLike.congr_fun hEq t

#print axioms exists_product_pushforward_factor

end

end Mumford.Betti
