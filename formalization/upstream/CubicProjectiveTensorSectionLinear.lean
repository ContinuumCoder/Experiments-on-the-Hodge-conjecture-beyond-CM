import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorSectionBilinear

/-! # Linearity of pure tensor sections -/

namespace MumfordUpstream.CubicProjectiveTensorSectionLinear

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

private def applyPureTensor {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens) :
    (M.val ⊗ N.val).obj (op U) →ₗ[X.ringCatSheaf.obj.obj (op U)] (M ⊗ N).val.obj (op U) :=
  ((TensorSections.monoidalTensorObjIso M N).inv.val.app (op U)).hom.comp
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (M.val ⊗ N.val)).app (op U)).hom

set_option backward.isDefEq.respectTransparency false in
def tensorSectionLinearLeft {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens) (y : Γ(N, U)) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(M ⊗ N, U) where
  toFun x := TensorSections.tensorSection M N U x y
  map_add' x z := by
    change applyPureTensor M N U ((x + z) ⊗ₜ y) =
      applyPureTensor M N U (x ⊗ₜ y) + applyPureTensor M N U (z ⊗ₜ y)
    rw [TensorProduct.add_tmul, map_add]
  map_smul' r x := TensorSectionBilinear.tensorSection_smul_left M N U r x y

set_option backward.isDefEq.respectTransparency false in
def tensorSectionLinearRight {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens) (x : Γ(M, U)) :
    Γ(N, U) →ₗ[Γ(X, U)] Γ(M ⊗ N, U) where
  toFun y := TensorSections.tensorSection M N U x y
  map_add' y z := by
    change applyPureTensor M N U (x ⊗ₜ (y + z)) =
      applyPureTensor M N U (x ⊗ₜ y) + applyPureTensor M N U (x ⊗ₜ z)
    rw [TensorProduct.tmul_add, map_add]
  map_smul' r y := TensorSectionBilinear.tensorSection_smul_right M N U r x y

#print axioms tensorSectionLinearLeft
#print axioms tensorSectionLinearRight

end

end MumfordUpstream.CubicProjectiveTensorSectionLinear
