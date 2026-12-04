import MumfordUpstream.CubicMeromorphicGerms
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! The analytic local ring acts on point distributions of order at most one
through its native first-jet quotient. Constant distributions carry the
residue-field action. -/

namespace MumfordUpstream.CubicAnalyticJets

open TrivSqZeroExt
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev AnalyticFirstJets (n : ℕ) := OriginGerm n ⧸ (originIdeal n) ^ 2

private def pointValueHom (n : ℕ) : OriginGerm n →ₐ[ℂ] ℂ where
  __ := valueHom 0
  commutes' c := valueHom_algebraMap n c

private def pointDerivativeLinear {n : ℕ} (i : Fin n) : OriginGerm n →ₗ[ℂ] ℂ :=
  (pointValueHom n).toLinearMap.comp (analyticCoordinateDerivation i).toLinearMap

@[simp] private theorem pointDerivativeLinear_apply {n : ℕ} (i : Fin n) (a : OriginGerm n) :
    pointDerivativeLinear i a = coordinateDerivative i a := value_derivativeGerm i a

private def firstJetMap (n : ℕ) : OriginGerm n →ₐ[ℂ] TrivSqZeroExt ℂ (Fin n → ℂ) where
  toFun a := ⟨valueHom 0 a, fun i => coordinateDerivative i a⟩
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero (valueHom (0 : Coordinates n))
    · funext i
      exact (pointDerivativeLinear_apply i 0).symm.trans (map_zero (pointDerivativeLinear i))
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one (valueHom (0 : Coordinates n))
    · funext i
      simpa using coordinateDerivative_const i 1
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add (valueHom (0 : Coordinates n)) a b
    · funext i
      exact coordinateDerivative_add i a b
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul (valueHom (0 : Coordinates n)) a b
    · funext i
      rw [snd_mul]
      simpa only [fst_mk, snd_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
        using (coordinateDerivative_mul i a b).trans
          (congrArg ((valueHom 0 a * coordinateDerivative i b) + ·) (mul_comm _ _))
  commutes' c := by
    apply TrivSqZeroExt.ext
    · exact valueHom_algebraMap n c
    · funext i
      exact coordinateDerivative_const i c

private theorem firstJetMap_eq_zero_iff {n : ℕ} (a : OriginGerm n) :
    firstJetMap n a = 0 ↔ a ∈ (originIdeal n) ^ 2 := by
  rw [mem_originIdeal_sq_iff, mem_originIdeal]
  constructor
  · intro h
    exact ⟨congrArg TrivSqZeroExt.fst h, fun i => congrFun (congrArg TrivSqZeroExt.snd h) i⟩
  · rintro ⟨h₀,h₁⟩
    exact TrivSqZeroExt.ext h₀ (funext h₁)

private theorem firstJetMap_surjective (n : ℕ) : Function.Surjective (firstJetMap n) := by
  rintro ⟨c,w⟩
  let a := algebraMap ℂ (OriginGerm n) c + ∑ i : Fin n, w i • coordinate n i
  refine ⟨a, TrivSqZeroExt.ext ?_ ?_⟩
  · change pointValueHom n a = c
    have hc (i : Fin n) : pointValueHom n (coordinate n i) = 0 := coordinate_value n i
    simp [a, hc]
  · funext j
    change coordinateDerivative j a = w j
    rw [← pointDerivativeLinear_apply]
    simp only [a, map_add, map_sum, map_smul, pointDerivativeLinear_apply, coordinateDerivative_const,
      zero_add, coordinateDerivative_coordinate, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Taylor expansion to first order identifies the actual analytic quotient
by the square of the maximal ideal with a square-zero extension. -/
def analyticFirstJetEquiv (n : ℕ) : AnalyticFirstJets n ≃ₐ[ℂ] TrivSqZeroExt ℂ (Fin n → ℂ) := by
  let I := (originIdeal n) ^ 2
  let q := Ideal.Quotient.liftₐ I (firstJetMap n) fun a => (firstJetMap_eq_zero_iff a).mpr
  have hq (a : OriginGerm n) : q (Ideal.Quotient.mk I a) = firstJetMap n a := rfl
  apply AlgEquiv.ofBijective q
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← firstJetMap_eq_zero_iff, map_sub, sub_eq_zero, ← hq, ← hq]
    exact h
  · intro x
    obtain ⟨a,ha⟩ := firstJetMap_surjective n x
    exact ⟨Ideal.Quotient.mk I a, (hq a).trans ha⟩

private theorem analyticFirstJetEquiv_mk {n : ℕ} (a : OriginGerm n) :
    analyticFirstJetEquiv n (Ideal.Quotient.mk ((originIdeal n)^2) a) = firstJetMap n a := rfl

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The genuine action on functionals is precomposition with multiplication
in the analytic jet algebra. -/
def pointJetAction (n : ℕ) (a : OriginGerm n) : Module.End ℂ (AnalyticFirstJets n →ₗ[ℂ] H) where
  toFun L := L.comp (LinearMap.mulLeft ℂ (Ideal.Quotient.mk ((originIdeal n)^2) a))
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

private theorem pointJetAction_apply {n : ℕ} (a : OriginGerm n)
    (L : AnalyticFirstJets n →ₗ[ℂ] H) (b : AnalyticFirstJets n) :
    pointJetAction n a L b = L (Ideal.Quotient.mk _ a * b) := rfl

private theorem pointJetAction_mk {n : ℕ} (a : OriginGerm n)
    (L : AnalyticFirstJets n →ₗ[ℂ] H) (b : OriginGerm n) :
    pointJetAction n a L (Ideal.Quotient.mk ((originIdeal n)^2) b) =
      L (Ideal.Quotient.mk ((originIdeal n)^2) (a * b)) := by
  rw [pointJetAction_apply, ← (Ideal.Quotient.mk ((originIdeal n)^2)).map_mul]

def valueFunctional (n : ℕ) (h : H) : AnalyticFirstJets n →ₗ[ℂ] H :=
  (((TrivSqZeroExt.fstHom ℂ ℂ (Fin n → ℂ)).toLinearMap).comp (analyticFirstJetEquiv n).toLinearMap).smulRight h

def derivativeFunctional {n : ℕ} (i : Fin n) (h : H) : AnalyticFirstJets n →ₗ[ℂ] H :=
  -((((LinearMap.proj i).comp (TrivSqZeroExt.sndHom (R := ℂ) (M := Fin n → ℂ))).comp
    (analyticFirstJetEquiv n).toLinearMap).smulRight h)

private theorem valueFunctional_mk {n : ℕ} (h : H) (a : OriginGerm n) :
    valueFunctional n h (Ideal.Quotient.mk _ a) = valueHom 0 a • h := by
  simp only [valueFunctional, LinearMap.smulRight_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply, analyticFirstJetEquiv_mk]
  rfl

private theorem derivativeFunctional_mk {n : ℕ} (i : Fin n) (h : H) (a : OriginGerm n) :
    derivativeFunctional i h (Ideal.Quotient.mk _ a) = -(coordinateDerivative i a • h) := by
  simp only [derivativeFunctional, LinearMap.neg_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, analyticFirstJetEquiv_mk]
  rfl

/-- Constant point distributions form a linear copy of the coefficient space. -/
def valueJetEmbedding (n : ℕ) : H →ₗ[ℂ] (AnalyticFirstJets n →ₗ[ℂ] H) where
  toFun := valueFunctional n
  map_add' h k := by
    apply LinearMap.ext
    intro b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [LinearMap.add_apply, valueFunctional_mk, valueFunctional_mk, valueFunctional_mk, smul_add]
  map_smul' c h := by
    apply LinearMap.ext
    intro b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [LinearMap.smul_apply, valueFunctional_mk, valueFunctional_mk, smul_comm]
    rfl

theorem valueJetEmbedding_injective (n : ℕ) : Function.Injective (valueJetEmbedding (H := H) n) := by
  intro h k he
  let e := Ideal.Quotient.mk ((originIdeal n)^2)
  have hval (t : H) : valueJetEmbedding n t (e 1) = t := by
    change valueFunctional n t (Ideal.Quotient.mk ((originIdeal n)^2) (1 : OriginGerm n)) = t
    rw [valueFunctional_mk (n := n) t (1 : OriginGerm n), map_one, one_smul]
  simpa only [hval] using congrArg (fun L : AnalyticFirstJets n →ₗ[ℂ] H => L (e 1)) he

/-- Order zero is the actual residue-field representation. -/
theorem pointJetAction_value {n : ℕ} (a : OriginGerm n) (h : H) :
    pointJetAction n a (valueFunctional n h) = valueHom 0 a • valueFunctional n h := by
  apply LinearMap.ext
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [pointJetAction_mk, valueFunctional_mk, LinearMap.smul_apply, valueFunctional_mk, map_mul, mul_smul]

/-- On first derivatives an analytic multiplier contributes its value in
order one and its derivative in order zero, with the direct-image sign. -/
theorem pointJetAction_derivative {n : ℕ} (a : OriginGerm n) (i : Fin n) (h : H) :
    pointJetAction n a (derivativeFunctional i h) =
      valueHom 0 a • derivativeFunctional i h - coordinateDerivative i a • valueFunctional n h := by
  apply LinearMap.ext
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [pointJetAction_mk, derivativeFunctional_mk, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, derivativeFunctional_mk, valueFunctional_mk, coordinateDerivative_mul, add_smul]
  simp only [mul_smul, smul_neg, sub_eq_add_neg, neg_add]
  rw [smul_comm (valueHom 0 b) (coordinateDerivative i a)]

#print axioms analyticFirstJetEquiv
#print axioms valueJetEmbedding_injective
#print axioms pointJetAction_value
#print axioms pointJetAction_derivative

end

end MumfordUpstream.CubicAnalyticJets
