import MumfordUpstream.CubicDivisorLocalOrientation
import OAI.AlgebraicGeometry.CycleClass.Geometric.ImmersionNormalFin

/-! The normal generator used by the cubic support comparison has the
same scalar normalization as the native complex Thom class. -/

namespace MumfordUpstream.CubicDivisorLocalOrientation

open CategoryTheory
open OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteComplexLocalPurity.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexLocalPurityNaturality.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalLocalPurity.Cycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

private theorem transport_normalization {M N Q : ModuleCat ℚ} (h : M = N) (e : M ≅ Q) (x : Q) :
    ((Eq.mp (congrArg (fun V : ModuleCat ℚ => V ≅ Q) h) e).inv) x =
      eqToHom h (e.inv x) := by
  subst N
  rfl

/-- In an arbitrary complex-linear coordinate on the normal line, the
cubic orientation is the pullback of exactly the standard dual class. -/
theorem normalLineOrientation_eq_coordinate (e : ℂ ≃L[ℂ] (Fin 1 → ℂ)) :
    normalLineOrientation = (complexLinearLocalCohomologyIso e 2).hom
      (complexNormalRationalDualClass 1) := by
  let r : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  let h := congrArg (fun p => finiteComplexLocalCohomology ℂ (2 * p)) r
  let f := cast (congrArg (fun p => ℂ ≃L[ℂ] (Fin p → ℂ)) r) (finiteComplexCoordinates ℂ)
  have h₀ : normalLineOrientation = eqToHom h (finiteComplexLocalClass ℂ) := by
    change ((Eq.mp (congrArg (fun V : ModuleCat ℚ => V ≅ ModuleCat.of ℚ ℚ) h)
      (finiteComplexTopCohomologyIso ℂ)).inv) 1 = _
    exact transport_normalization h (finiteComplexTopCohomologyIso ℂ) 1
  have h₁ : eqToHom h (finiteComplexLocalClass ℂ) = complexCoordinateLocalClass f := by
    rw [finiteComplexLocalClass_eq_coordinate]
    exact complexCoordinateLocalClass_cast r (finiteComplexCoordinates ℂ)
  exact h₀.trans (h₁.trans (complexCoordinateLocalClass_eq f e))

#print axioms normalLineOrientation_eq_coordinate

end
end MumfordUpstream.CubicDivisorLocalOrientation
