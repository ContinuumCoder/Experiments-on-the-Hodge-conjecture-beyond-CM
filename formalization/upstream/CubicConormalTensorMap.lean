import Mumford.CubicIdealQuotientLogWedge

/-! The natural tensor map comparing the source and target conormal
kernels along any map respecting the boundary ideals. -/

namespace Mumford.Cubic

open KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  (I : Ideal A) (J : Ideal B) (h : I ≤ J.comap (algebraMap A B))

/-- The coordinate homomorphism restricts to a linear map of
the two indicated ideals. -/
def logIdealCoeffMap : I →ₗ[A] J where
  toFun a := ⟨algebraMap A B a.val, h a.property⟩
  map_add' a b := Subtype.ext (map_add (algebraMap A B) a.val b.val)
  map_smul' r a := by
    apply Subtype.ext
    change algebraMap A B (r * a.val) = r • (algebraMap A B a.val)
    rw [map_mul, Algebra.smul_def]

/-- Pullback on the actual tensor of the conormal ideal with
regular exterior coefficients. -/
def logConormalTensorMap (q : ℕ) :
    I ⊗[A] (⋀[A]^q Ω[A⁄K]) →ₗ[A] J ⊗[B] (⋀[B]^q Ω[B⁄K]) :=
  (TensorProduct.mapOfCompatibleSMul B A A J (⋀[B]^q Ω[B⁄K])).comp
    (TensorProduct.map (logIdealCoeffMap I J h) (coefficientExteriorMap K A B q))

theorem logConormalTensorMap_tmul (q : ℕ) (a : I) (v : ⋀[A]^q Ω[A⁄K]) :
    logConormalTensorMap (K := K) I J h q (a ⊗ₜ[A] v) =
      (logIdealCoeffMap I J h a) ⊗ₜ[B] (coefficientExteriorMap K A B q v) := by
  rw [logConormalTensorMap, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.mapOfCompatibleSMul_tmul]

/-- The conormal square commutes on arbitrary coefficients, after
extending the wedge relation from pure tensors by linearity. -/
theorem logConormalTensorMap_wedge (q : ℕ) (w : I ⊗[A] (⋀[A]^q Ω[A⁄K])) :
    idealFormQuotientRestriction I J h (q+1) (TensorProduct.lift (idealQuotientLogWedge I q) w) =
      TensorProduct.lift (idealQuotientLogWedge J q) (logConormalTensorMap (K := K) I J h q w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a v =>
    rw [TensorProduct.lift.tmul, logConormalTensorMap_tmul, TensorProduct.lift.tmul]
    exact idealQuotientLogWedge_restrict I J h q a v
  | add x y hx hy => simp only [map_add, hx, hy]

#print axioms logConormalTensorMap_wedge

end
end Mumford.Cubic
