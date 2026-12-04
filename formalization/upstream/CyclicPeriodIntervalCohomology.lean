import MumfordUpstream.CyclicPeriodIntervalHermitianPairing
import MumfordUpstream.CyclicPeriodIntersectionDeck
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Transport the character average on the actual compact interval chains through
Poincaré duality to the primitive cup pairing. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)

private abbrev H := (compactPeriodVariety b p hp).rationalCohomology 1
private abbrev L := compactPeriodRationalH1 b p hp
private abbrev R := compactPeriodRationalDeck b p hp ζ hζ
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev F := compactPeriodCurveDuality b p hp

theorem compactPeriodCurveDuality_baseChange_deck (K : Subfield ℂ) (x : K ⊗[ℚ] H b p hp) :
    compactPeriodHomologyDeck K b p hp ζ hζ
      ((F b p hp).hom.hom.baseChange K ((R b p hp ζ hζ).baseChange K x)) =
      (F b p hp).hom.hom.baseChange K x := by
  let U := (F b p hp).hom.hom
  let T := (singularHomologyPushforward (R := ℚ) (compactPeriodDeckPointMap b p hp ζ hζ) 1).hom
  have h : T.comp (U.comp (R b p hp ζ hζ)) = U :=
    LinearMap.ext (compactPeriodCurveDuality_deck b p hp ζ hζ)
  have h' := congrArg (LinearMap.baseChange K) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h'
  exact LinearMap.congr_fun h' x

theorem compactPeriodCurveDuality_baseChange_intersection (K : Type*) [Field K] [Algebra ℚ K]
    (x y : K ⊗[ℚ] H b p hp) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      ((F b p hp).hom.hom.baseChange K x) ((F b p hp).hom.hom.baseChange K y) =
      (compactPeriodRationalCup b p hp).baseChange K y x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add,LinearMap.add_apply,h₁,h₂]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add,LinearMap.add_apply,h₁,h₂]
    | tmul c y =>
      have h := compactPeriodCurveIntersection_dual_cup b p hp x y
      change compactPeriodCurveIntersectionForm b p hp ((F b p hp).hom x) ((F b p hp).hom y) =
        compactPeriodRationalCup b p hp y x at h
      simp only [LinearMap.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,h,mul_comm a c]

theorem compactPeriodCurveDuality_baseChange_rightInverse (K : Subfield ℂ) :
    Function.RightInverse ((F b p hp).inv.hom.baseChange K) ((F b p hp).hom.hom.baseChange K) := by
  intro x
  have h : (F b p hp).hom.hom.comp (F b p hp).inv.hom = LinearMap.id :=
    LinearMap.ext fun u => ConcreteCategory.congr_hom (F b p hp).inv_hom_id u
  have h' := congrArg (LinearMap.baseChange K) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_id] at h'
  exact LinearMap.congr_fun h' x

theorem compactPeriodCurveDuality_baseChange_leftInverse (K : Subfield ℂ) :
    Function.LeftInverse ((F b p hp).inv.hom.baseChange K) ((F b p hp).hom.hom.baseChange K) := by
  intro x
  have h : (F b p hp).inv.hom.comp (F b p hp).hom.hom = LinearMap.id :=
    LinearMap.ext fun u => ConcreteCategory.congr_hom (F b p hp).hom_inv_id u
  have h' := congrArg (LinearMap.baseChange K) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_id] at h'
  exact LinearMap.congr_fun h' x

theorem compactPeriodCurveDualityInv_baseChange_deck (K : Subfield ℂ) (y : compactPeriodScalarH1 K b p hp) :
    (R b p hp ζ hζ).baseChange K ((F b p hp).inv.hom.baseChange K
        (compactPeriodHomologyDeck K b p hp ζ hζ y)) = (F b p hp).inv.hom.baseChange K y := by
  let T := compactPeriodHomologyDeck K b p hp ζ hζ
  let Rₖ := (R b p hp ζ hζ).baseChange K
  let I := (F b p hp).inv.hom.baseChange K
  let U := (F b p hp).hom.hom.baseChange K
  have h := compactPeriodCurveDuality_baseChange_deck b p hp ζ hζ K (I (T y))
  change T (U (Rₖ (I (T y)))) = U (I (T y)) at h
  rw [compactPeriodCurveDuality_baseChange_rightInverse b p hp K (T y)] at h
  have hPower : T^b.coverDegree = 1 := compactPeriodHomologyDeck_order K b p hp ζ hζ
  have hInj : Function.Injective T := by
    have hd : b.coverDegree - 1 + 1 = b.coverDegree :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero)
    apply Function.LeftInverse.injective (g := T^(b.coverDegree-1))
    intro v
    rw [← End.mul_apply,← pow_succ,hd,hPower,End.one_apply]
  have hEq := congrArg I (hInj h)
  rw [compactPeriodCurveDuality_baseChange_leftInverse b p hp K] at hEq
  exact hEq

/-- The covariant inverse-character part of a compact homology class
is the contravariant direct-character part of its Poincaré dual. -/
theorem compactPeriodHomologyCharacterProjection_dual_eigen (K : Subfield ℂ)
    (z : K) (hz : z^b.coverDegree = 1) (u : compactPeriodScalarH1 K b p hp) :
    (R b p hp ζ hζ).baseChange K ((F b p hp).inv.hom.baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u)) =
    z • ((F b p hp).inv.hom.baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u)) := by
  let T := compactPeriodHomologyDeck K b p hp ζ hζ
  let Rₖ := (R b p hp ζ hζ).baseChange K
  let I := (F b p hp).inv.hom.baseChange K
  let w := compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h,zero_pow b.coverDegree_ne_zero] at hz
    exact zero_ne_one hz
  have hEigen : T w = z⁻¹ • w :=
    compactPeriodHomologyCharacterProjection_eigen K b p hp ζ hζ z hz u
  have h : Rₖ (I (T w)) = I w := compactPeriodCurveDualityInv_baseChange_deck b p hp ζ hζ K w
  rw [hEigen,map_smul,map_smul] at h
  change Rₖ (I w) = z • I w
  calc
    Rₖ (I w) = z • (z⁻¹ • Rₖ (I w)) := (smul_inv_smul₀ hz₀ _).symm
    _ = z • I w := congrArg (z • ·) h

/-- The actual projected interval class has Poincaré dual in the
primitive summand, because the primitive factor vanishes at its character. -/
theorem compactPeriodHomologyCharacterProjection_dual_primitive (K : Subfield ℂ)
    (z : K) (hz : IsPrimitiveRoot z b.coverDegree) (u : compactPeriodScalarH1 K b p hp) :
    let v := (F b p hp).inv.hom.baseChange K (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u)
    (P b p hp ζ hζ).baseChange K v = v := by
  dsimp only
  let W := K ⊗[ℚ] H b p hp
  let Rₖ : End K W := (R b p hp ζ hζ).baseChange K
  let v := (F b p hp).inv.hom.baseChange K
    (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u)
  have hev := compactPeriodHomologyCharacterProjection_dual_eigen b p hp ζ hζ K z hz.pow_eq_one u
  change Rₖ v = z • v at hev
  have hpFactor : (aeval Rₖ (primitiveDeckFactor b)) v = 0 := by
    have hMap : (algebraMap K (End K W)).comp (algebraMap ℚ K) = algebraMap ℚ (End K W) :=
      RingHom.ext fun x => (IsScalarTower.algebraMap_apply ℚ K (End K W) x).symm
    rw [Polynomial.aeval_eq_aeval_map hMap,
      Module.End.aeval_apply_of_mem_apply_eq_smul hev,Polynomial.eval_map,
      primitiveDeckFactor_eval₂ b z hz,zero_smul]
  have hBC : (P b p hp ζ hζ).baseChange K v = (aeval Rₖ (primitiveDeckProjectorPolynomial b)) v := by
    have hEq : (P b p hp ζ hζ).baseChange K = aeval Rₖ (primitiveDeckProjectorPolynomial b) :=
      (aeval_algHom_apply (Module.End.baseChangeHom ℚ K (H b p hp))
        (R b p hp ζ hζ) (primitiveDeckProjectorPolynomial b)).symm
    exact LinearMap.congr_fun hEq v
  rw [hBC]
  exact primitiveDeckProjector_fixes_ker b Rₖ v hpFactor

/-- The rational primitive class carried by an ordinary compact
homology class, obtained by actual Poincaré duality and projection. -/
def compactPeriodPrimitiveOfHomology (u : L b p hp) :
    (P b p hp ζ hζ).range :=
  (P b p hp ζ hζ).rangeRestrict ((F b p hp).inv u)

/-- The primitive projector can be applied before taking either of the
two homology character averages. -/
theorem compactPeriodHomologyCharacterProjection_projectPrimitive (K : Subfield ℂ)
    (z : K) (hz : IsPrimitiveRoot z b.coverDegree) (u : L b p hp) :
    compactPeriodHomologyCharacterProjection K b p hp ζ hζ z
      ((1 : K) ⊗ₜ[ℚ] (F b p hp).hom
        ((compactPeriodPrimitiveOfHomology b p hp ζ hζ u).val)) =
    compactPeriodHomologyCharacterProjection K b p hp ζ hζ z ((1 : K) ⊗ₜ[ℚ] u) := by
  let T := compactPeriodHomologyDeck K b p hp ζ hζ
  let Rₖ : End K (K ⊗[ℚ] H b p hp) := (R b p hp ζ hζ).baseChange K
  let Pₖ : End K (K ⊗[ℚ] H b p hp) := (P b p hp ζ hζ).baseChange K
  let I := (F b p hp).inv.hom.baseChange K
  let U := (F b p hp).hom.hom.baseChange K
  let J := U.comp (Pₖ.comp I)
  let Q := compactPeriodHomologyCharacterProjection K b p hp ζ hζ z
  have hIU := compactPeriodCurveDuality_baseChange_leftInverse b p hp K
  have hUI := compactPeriodCurveDuality_baseChange_rightInverse b p hp K
  have hRIT := compactPeriodCurveDualityInv_baseChange_deck b p hp ζ hζ K
  have hTUR := compactPeriodCurveDuality_baseChange_deck b p hp ζ hζ K
  have hRI : Function.Injective (Rₖ.comp I) := by
    apply Function.Injective.comp _ hUI.injective
    intro v w h
    have hT : T (U (Rₖ v)) = T (U (Rₖ w)) := congrArg (fun x => T (U x)) h
    have h' : U v = U w := (hTUR v).symm.trans (hT.trans (hTUR w))
    exact hIU.injective h'
  have hRP : Rₖ * Pₖ = Pₖ * Rₖ := by
    let g := Module.End.baseChangeHom ℚ K (H b p hp)
    have h := congrArg g (compactPeriodRationalDeck_commutes_projector b p hp ζ hζ)
    exact (map_mul g (R b p hp ζ hζ) (P b p hp ζ hζ)).symm.trans
      (h.trans (map_mul g (P b p hp ζ hζ) (R b p hp ζ hζ)))
  have hTJ (v : compactPeriodScalarH1 K b p hp) : T (J v) = J (T v) := by
    apply hRI
    change Rₖ (I (T (U (Pₖ (I v))))) = Rₖ (I (U (Pₖ (I (T v)))))
    rw [hRIT,hIU,hIU,← End.mul_apply,hRP,End.mul_apply,hRIT]
  have hPow (n : ℕ) (v : compactPeriodScalarH1 K b p hp) :
      (T^n) (J v) = J ((T^n) v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',End.mul_apply,End.mul_apply,ih,hTJ]
  have hQJ (v : compactPeriodScalarH1 K b p hp) : Q (J v) = J (Q v) := by
    simp only [Q,compactPeriodHomologyCharacterProjection_apply]
    change ((b.coverDegree : K)⁻¹) • (∑ k ∈ Finset.range b.coverDegree, z^k • (T^k) (J v)) =
      J (((b.coverDegree : K)⁻¹) • (∑ k ∈ Finset.range b.coverDegree, z^k • (T^k) v))
    simp only [hPow,map_smul,map_sum]
  have hFixed (v : compactPeriodScalarH1 K b p hp) : J (Q v) = Q v := by
    change U (Pₖ (I (Q v))) = Q v
    rw [compactPeriodHomologyCharacterProjection_dual_primitive b p hp ζ hζ K z hz v,hUI]
  change Q (J ((1 : K) ⊗ₜ[ℚ] u)) = Q ((1 : K) ⊗ₜ[ℚ] u)
  rw [hQJ,hFixed]

#print axioms compactPeriodCurveDuality_baseChange_intersection
#print axioms compactPeriodHomologyCharacterProjection_dual_eigen
#print axioms compactPeriodHomologyCharacterProjection_dual_primitive
#print axioms compactPeriodHomologyCharacterProjection_projectPrimitive

end

end MumfordUpstream.CyclicPeriodCompactCurve
