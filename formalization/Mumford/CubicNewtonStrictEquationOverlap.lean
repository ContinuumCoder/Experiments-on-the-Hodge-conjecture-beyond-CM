import Mumford.CubicWitnessNewtonStrictScheme
import Mumford.CubicToricIdealLaurent

/-! Extracted monomials have the same orders on the shared rays.
Their ratios are units on the actual affine overlaps, where they
relate the defining equations of the strict transform. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

def chartHeightCharacter (a : Fin 29) (h : Fin 11 → ℕ) : LatticeCharacter :=
  chartCharacterOfPowers a (fun i => h ((chart a).point i))

theorem chartHeightCharacter_pairing (a : Fin 29) (h : Fin 11 → ℕ) (p : Fin 11)
    (hp : rayInChart p a) : characterPairing (chartHeightCharacter a h) p = h p := by
  obtain ⟨i,hi⟩ := hp
  rw [hi,← chartCharacterPowers_eq_pairing,chartHeightCharacter,chartCharacterPowers_characterOfPowers]

def faceHeightExponent (a : Fin 29) (h : Fin 11 → ℕ) (S : NewtonFace)
    (ha : S ≤ maximalFace a) : rayCharacterMonoid S :=
  ⟨chartHeightCharacter a h,fun p hp => by
    rw [chartHeightCharacter_pairing a h p ((mem_chartRaySet a p).mp (ha hp))]
    exact Int.natCast_nonneg _⟩

def faceHeightMonomial (a : Fin 29) (h : Fin 11 → ℕ) (S : NewtonFace)
    (ha : S ≤ maximalFace a) : NewtonFaceRing S :=
  AddMonoidAlgebra.single (faceHeightExponent a h S ha) 1

theorem faceHeightMonomial_restrict (a : Fin 29) (h : Fin 11 → ℕ) (S : NewtonFace)
    (ha : S ≤ maximalFace a) : rayRingRestriction ha (faceHeightMonomial a h (maximalFace a) le_rfl) =
      faceHeightMonomial a h S ha := by
  rw [faceHeightMonomial,faceHeightMonomial,rayRingRestriction,AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  rfl

theorem faceHeightMonomial_polynomial (a : Fin 29) (h : Fin 11 → ℕ) :
    actualNewtonChartPolynomialEquiv a (faceHeightMonomial a h (maximalFace a) le_rfl) =
      monomial (Finsupp.equivFunOnFinite.symm fun j => h ((chart a).point j)) 1 := by
  change AddMonoidAlgebra.mapDomain (maximalExponentEquiv a)
    (AddMonoidAlgebra.mapDomain (maximalFaceCharacterEquiv a)
      (AddMonoidAlgebra.single (faceHeightExponent a h (maximalFace a) le_rfl) 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single,AddMonoidAlgebra.mapDomain_single]
  apply congrArg (fun d : Fin 5 →₀ ℕ => monomial d (1 : ℂ))
  ext i
  change (chartCharacterPowers a (chartHeightCharacter a h) i).toNat = h ((chart a).point i)
  rw [chartHeightCharacter,chartCharacterPowers_characterOfPowers,Int.toNat_natCast]

def faceStrictEquation (a : Fin 29) (F : MvPolynomial NewtonVariable ℂ) (S : NewtonFace)
    (ha : S ≤ maximalFace a) : NewtonFaceRing S :=
  rayRingRestriction ha ((actualNewtonChartPolynomialEquiv a).symm (strictPolynomial a F))

theorem faceStrictEquation_factor (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0)
    (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) (S : NewtonFace) (ha : S ≤ maximalFace a) :
    let F := normalizedLocalPolynomial κ δ f + G
    ambientRingToFace S (rename variableIndex F) =
      faceHeightMonomial a rayMinimum S ha * faceStrictEquation a F S ha := by
  intro F
  let e := actualNewtonChartPolynomialEquiv a
  have hEq : ambientRingToFace (maximalFace a) (rename variableIndex F) =
      faceHeightMonomial a rayMinimum (maximalFace a) le_rfl * e.symm (strictPolynomial a F) := by
    apply e.injective
    have hPull := DFunLike.congr_fun (witnessNewtonPolynomialPullback_eq_actual a) F
    change witnessNewtonPolynomialPullback a F = e (ambientRingToFace (maximalFace a) (rename variableIndex F)) at hPull
    rw [← hPull,map_mul,faceHeightMonomial_polynomial,RingEquiv.apply_symm_apply]
    have hIdx : (fun i => rayMinimum ((chart a).point i)) = minimumExponent a :=
      funext (rayMinimum_eq_chart a)
    rw [hIdx]
    exact witnessNewtonPolynomialPullback_factor κ δ f hκ ht G hG a
  have hRestrict := DFunLike.congr_fun (ambientRingToFace_restrict ha) (rename variableIndex F)
  rw [← hRestrict,RingHom.comp_apply,hEq,map_mul,faceHeightMonomial_restrict]
  rfl

def faceCharacterUnit (S : NewtonFace) (u : LatticeCharacter)
    (hu : ∀ p ∈ S.val, characterPairing u p = 0) : (NewtonFaceRing S)ˣ := by
  let x : rayCharacterMonoid S := ⟨u,fun p hp => (hu p hp).ge⟩
  let y : rayCharacterMonoid S := ⟨-u,fun p hp => by rw [characterPairing_neg,hu p hp,neg_zero]⟩
  refine ⟨AddMonoidAlgebra.single x 1,AddMonoidAlgebra.single y 1,?_,?_⟩
  ·
    rw [AddMonoidAlgebra.single_mul_single,one_mul]
    have h : x + y = 0 := Subtype.ext (add_neg_cancel u)
    rw [h] <;> rfl
  ·
    rw [AddMonoidAlgebra.single_mul_single,one_mul]
    have h : y + x = 0 := Subtype.ext (neg_add_cancel u)
    rw [h] <;> rfl

def faceHeightTransition (S : NewtonFace) (a b : Fin 29) (ha : S ≤ maximalFace a)
    (hb : S ≤ maximalFace b) (h : Fin 11 → ℕ) : (NewtonFaceRing S)ˣ :=
  faceCharacterUnit S (chartHeightCharacter a h - chartHeightCharacter b h) (fun p hp => by
    rw [characterPairing_sub,
      chartHeightCharacter_pairing a h p ((mem_chartRaySet a p).mp (ha hp)),
      chartHeightCharacter_pairing b h p ((mem_chartRaySet b p).mp (hb hp)),sub_self])

theorem faceHeightTransition_cocycle (S : NewtonFace) (a b c : Fin 29) (ha : S ≤ maximalFace a)
    (hb : S ≤ maximalFace b) (hc : S ≤ maximalFace c) (h : Fin 11 → ℕ) :
    faceHeightTransition S a b ha hb h * faceHeightTransition S b c hb hc h =
      faceHeightTransition S a c ha hc h := by
  apply Units.ext
  simp only [Units.val_mul,faceHeightTransition,faceCharacterUnit,AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  apply Subtype.ext
  change (chartHeightCharacter a h - chartHeightCharacter b h) +
    (chartHeightCharacter b h - chartHeightCharacter c h) =
    chartHeightCharacter a h - chartHeightCharacter c h
  abel

theorem faceHeightTransition_mul (S : NewtonFace) (a b : Fin 29) (ha : S ≤ maximalFace a)
    (hb : S ≤ maximalFace b) (h : Fin 11 → ℕ) :
    faceHeightMonomial b h S hb * (faceHeightTransition S a b ha hb h).val = faceHeightMonomial a h S ha := by
  simp only [faceHeightMonomial,faceHeightTransition,faceCharacterUnit,AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  exact Subtype.ext (add_sub_cancel _ _)

theorem faceHeightMonomial_mul_cancel (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (h : Fin 11 → ℕ) :
    Function.Injective fun x : NewtonFaceRing S => faceHeightMonomial a h S ha * x := by
  intro x y hEq
  apply rayRingToLaurent_injective S
  have he := congrArg (rayRingToLaurent S) hEq
  change rayRingToLaurent S (faceHeightMonomial a h S ha * x) =
    rayRingToLaurent S (faceHeightMonomial a h S ha * y) at he
  simp only [map_mul,faceHeightMonomial,rayRingToLaurent,AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single,canonicalCharacterInclusion,faceHeightExponent] at he
  have hu : IsUnit (AddMonoidAlgebra.single (chartHeightCharacter a h) (1 : ℂ) : LaurentRing) := by
    refine ⟨⟨AddMonoidAlgebra.single (chartHeightCharacter a h) 1,
      AddMonoidAlgebra.single (-chartHeightCharacter a h) 1,?_,?_⟩,rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,mul_one] <;> rfl
    · rw [AddMonoidAlgebra.single_mul_single,neg_add_cancel,mul_one] <;> rfl
  exact hu.mul_left_cancel he

theorem faceStrictEquation_overlap (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0)
    (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (S : NewtonFace) (a b : Fin 29) (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    let F := normalizedLocalPolynomial κ δ f + G
    faceStrictEquation b F S hb =
      (faceHeightTransition S a b ha hb rayMinimum).val * faceStrictEquation a F S ha := by
  intro F
  apply faceHeightMonomial_mul_cancel S b hb rayMinimum
  change faceHeightMonomial b rayMinimum S hb * faceStrictEquation b F S hb =
    faceHeightMonomial b rayMinimum S hb *
      ((faceHeightTransition S a b ha hb rayMinimum).val * faceStrictEquation a F S ha)
  rw [← mul_assoc,faceHeightTransition_mul,← faceStrictEquation_factor κ δ f hκ ht G hG b S hb,
    ← faceStrictEquation_factor κ δ f hκ ht G hG a S ha]

def exceptionalBoundaryHeight (p : Fin 11) : ℕ := if 5 ≤ p.val then 1 else 0

theorem faceHeightMonomial_exceptional (a : Fin 29) :
    actualNewtonChartPolynomialEquiv a (faceHeightMonomial a exceptionalBoundaryHeight (maximalFace a) le_rfl) =
      chartExceptionalEquation a := by
  rw [faceHeightMonomial_polynomial,chartExceptionalEquation]
  have h := MvPolynomial.prod_X_pow (R := ℂ) (fun _ : Fin 5 => 1) (chartExceptionalAxes a)
  simp only [pow_one] at h
  rw [h]
  apply congrArg (fun d : Fin 5 →₀ ℕ => monomial d (1 : ℂ))
  ext i
  change exceptionalBoundaryHeight ((chart a).point i) =
    Finsupp.indicator (chartExceptionalAxes a) (fun _ _ => 1) i
  rw [Finsupp.indicator_apply]
  simp [chartExceptionalAxes,exceptionalBoundaryHeight]

theorem faceExceptionalBoundary_overlap (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    rayRingRestriction ha ((actualNewtonChartPolynomialEquiv a).symm (chartExceptionalEquation a)) =
      (faceHeightTransition S a b ha hb exceptionalBoundaryHeight).val *
        rayRingRestriction hb ((actualNewtonChartPolynomialEquiv b).symm (chartExceptionalEquation b)) := by
  rw [← faceHeightMonomial_exceptional a,← faceHeightMonomial_exceptional b,
    RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply,
    faceHeightMonomial_restrict,faceHeightMonomial_restrict]
  exact (faceHeightTransition_mul S a b ha hb exceptionalBoundaryHeight).symm.trans (mul_comm _ _)

#print axioms faceStrictEquation_overlap
#print axioms faceExceptionalBoundary_overlap
#print axioms faceHeightTransition_cocycle

end
end Mumford.Cubic.Toric
