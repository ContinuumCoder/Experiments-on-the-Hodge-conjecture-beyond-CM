import MumfordUpstream.BirationalPushPull
import MumfordUpstream.CurveCupHodge
import MumfordUpstream.NativeMarkedAuxiliaryWords

/-! The two elliptic factors of the curve product can be tested in their
prescribed quadratic coordinates using the degree of the comparison. -/

namespace Mumford.QuaternionHodgeStructure

open AlgebraicGeometry CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM Mumford.Betti
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

private theorem pairing_baseChange_skew {U : Type*} [AddCommGroup U] [Module ℚ U]
    (Q : LinearMap.BilinForm ℚ U) (h : ∀ x y, Q x y = -Q y x) (x y : Complexification U) :
    LinearMap.BilinForm.baseChange ℂ Q x y = -LinearMap.BilinForm.baseChange ℂ Q y x := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,neg_add_rev,add_comm]
  | tmul c x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add,LinearMap.add_apply,hy,hz,neg_add_rev,add_comm]
    | tmul d y =>
      rw [LinearMap.BilinForm.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,h x y,neg_smul,mul_comm c d]

private theorem finTwo_eq_of_ne_of_ne {i j k : Fin 2} (hj : i ≠ j) (hk : i ≠ k) : j = k := by
  apply Fin.ext
  have h₁ : i.val ≠ j.val := fun e => hj (Fin.ext e)
  have h₂ : i.val ≠ k.val := fun e => hk (Fin.ext e)
  omega

private theorem alternatingFinTwoBasis_cross_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : LinearMap.BilinForm ℂ V) (hQ : Q ≠ 0) (b : Basis (Fin 2) ℂ V)
    (hSkew : ∀ x y, Q x y = -Q y x) (i j : Fin 2) (hij : i ≠ j) : Q (b i) (b j) ≠ 0 := by
  intro hz
  apply hQ
  apply b.ext
  intro k
  apply b.ext
  intro l
  rw [LinearMap.zero_apply,LinearMap.zero_apply]
  by_cases hkl : k = l
  · subst l
    linear_combination (hSkew (b k) (b k)) / 2
  · by_cases hk : k = i
    · subst k
      have hl : l = j := finTwo_eq_of_ne_of_ne hkl hij
      rwa [hl]
    · have hk' : k = j := finTwo_eq_of_ne_of_ne (Ne.symm hk) hij
      have hl : l = i := finTwo_eq_of_ne_of_ne (hk' ▸ hkl) (Ne.symm hij)
      rw [hk',hl,hSkew (b j) (b i),hz,neg_zero]

variable {L : Type} [Field L] [NumberField L] [Algebra ℚ L] [NumberField.IsCMField L]

/-- An actual nonzero-degree morphism to the realized quadratic elliptic
factor preserves the alternating pairing on its two marked eigenlines
up to a nonzero scalar. -/
theorem exists_markedEllipticCurvePullback_eigenpairing (hL : finrank ℚ L = 2)
    (ε : TypeHodgeStructure.CMEmbeddingType L)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (C : Variety) (hC : C.complexDimension = 1) (hA : R.abelianVariety.variety.complexDimension = 1)
    (g : C.toOver ⟶ R.abelianVariety.toOver)
    (hProper : IsProper g.left)
    (hGen : g.left (genericPoint C.carrier) = genericPoint R.abelianVariety.variety.carrier)
    (hDeg : g.left.residueDegree (genericPoint C.carrier) ≠ 0) (σ : L →ₐ[ℚ] ℂ) :
    ∃ e : Fin 2 → ℂ, (∀ j, e j ≠ 0) ∧ ∀ i j : Fin 2,
      LinearMap.BilinForm.baseChange ℂ (pairingLinear C 1 1 (by rw [hC]))
        ((pullback g 1).baseChange ℂ (markedEllipticEigenvector ε R σ i))
        ((pullback g 1).baseChange ℂ (markedEllipticEigenvector ε R σ j)) =
        if i = j then 0 else e j := by
  let A := R.abelianVariety.variety
  let P := pairingLinear A 1 1 (by rw [hA])
  let Q := pairingLinear C 1 1 (by rw [hC])
  let d := g.left.residueDegree (genericPoint C.carrier)
  let P' := LinearMap.BilinForm.baseChange ℂ P
  let v := markedEllipticEigenvector ε R σ
  have hQ (x y : A.rationalCohomology 1) :
      Q (pullback g 1 x) (pullback g 1 y) = (d : ℚ) * P x y := by
    rw [show Q (pullback g 1 x) (pullback g 1 y) = pairing C 1 1 (by rw [hC])
      (pullback g 1 x) (pullback g 1 y) from rfl, ← pairing_pushforward g 1 1 1
        (by rw [hC]) (by rw [hA]),pushforward_pullback_of_genericPoint g hProper hGen 1 1]
    change P ((d : ℚ) • x) y = _
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have hc (x y : Complexification (A.rationalCohomology 1)) :
      LinearMap.BilinForm.baseChange ℂ Q ((pullback g 1).baseChange ℂ x) ((pullback g 1).baseChange ℂ y) =
        (d : ℂ) * P' x y := by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,mul_add]
    | tmul a x =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add,hy,hz,mul_add]
      | tmul b y =>
        change _ = algebraMap ℚ ℂ (d : ℚ) * _
        simp only [P',LinearMap.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,hQ,Algebra.smul_def,map_mul]
        ring
  have hs (x y : Complexification (A.rationalCohomology 1)) : P' x y = -P' y x := by
    apply pairing_baseChange_skew
    intro x y
    change pairing A 1 1 (by rw [hA]) x y = -pairing A 1 1 (by rw [hA]) y x
    simpa only [pairingLinear_apply,Nat.reduceMul,pow_one,neg_smul,one_smul] using
      (pairing_middle_graded_comm A 1 (by rw [hA]) x y)
  have hcd : Fintype.card (Fin 2) = finrank ℂ (Complexification (A.rationalCohomology 1)) := by
    rw [Module.finrank_baseChange, ← R.comparison.finrank_eq, hL, Fintype.card_fin]
  have hi := markedEllipticEigenvector_linearIndependent ε R σ
  let b := basisOfLinearIndependentOfCardEqFinrank hi hcd
  have hb (j : Fin 2) : b j = v j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi hcd) j
  have hP' : P' ≠ 0 := by
    let : FaithfulSMul ℚ ℂ :=
      (faithfulSMul_iff_algebraMap_injective ℚ ℂ).mpr (algebraMap ℚ ℂ).injective
    intro hz
    have hP : P = 0 := (LinearMap.BilinForm.baseChange_eq_zero_iff P (A := ℂ)).mp hz
    have hND := (curvePairing_alternating_nondegenerate A hA).2
    have h := hND.1 (R.comparison (1 : L))
      (fun y => by change P (R.comparison 1) y = 0; rw [hP,LinearMap.zero_apply,LinearMap.zero_apply])
    exact one_ne_zero (R.comparison.injective (h.trans (map_zero R.comparison).symm))
  have hne (i j : Fin 2) (h : i ≠ j) : P' (v i) (v j) ≠ 0 := by
    rw [← hb i,← hb j]
    exact alternatingFinTwoBasis_cross_ne_zero P' hP' b hs i j h
  refine ⟨fun j => (d : ℂ) * P' (v (1 - j)) (v j),fun j => ?_,?_⟩
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr hDeg) (hne _ _ (by fin_cases j <;> decide))
  · intro i j
    rw [hc]
    by_cases h : i = j
    · subst i
      have hz : P' (v j) (v j) = 0 := by linear_combination (hs (v j) (v j)) / 2
      rw [if_pos rfl]
      change (d : ℂ) * P' (v j) (v j) = 0
      rw [hz,mul_zero]
    · have h' : j ≠ 1 - j := by fin_cases j <;> decide
      have hi' : i = 1 - j := finTwo_eq_of_ne_of_ne (Ne.symm h) h'
      rw [if_neg h]
      exact congrArg (fun i => (d : ℂ) * P' (v i) (v j)) hi'

#print axioms exists_markedEllipticCurvePullback_eigenpairing

end

end Mumford.QuaternionHodgeStructure
