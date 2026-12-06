import MumfordUpstream.CartierNormalizedDualTrivializes

/-! The over-site trivialization of a dual line sends its frame
functional to the unit section. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance dualOverFrameRingCommutative (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

/-- The actual dual sheaf chart takes the functional which
trivializes the original line to the constant section one. -/
theorem dualOverIso_frame_evaluation {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) (V : Over U) :
    let R := X.ringCatSheaf
    let d := Dual.SheafOfModules.dualOverIsoOfIso R M U e
    d.hom.val.app (op V)
      (Dual.SheafOfModules.restrictOverTrivialization R M U e V).hom =
        (1 : R.obj.obj (op V.left)) := by
  dsimp only
  let R := X.ringCatSheaf
  let g := Dual.SheafOfModules.restrictOverTrivialization R M U e V
  change Dual.SheafOfModules.dualTrivializationLinearEquiv R M V.left g g.hom = 1
  change Dual.SheafOfModules.dualUnitLinearEquiv R V.left (g.inv ≫ g.hom) = 1
  rw [g.inv_hom_id]
  change Dual.SheafOfModules.dualUnitSectionsEquiv R V.left (𝟙 _) = 1
  rw [Dual.SheafOfModules.dualUnitSectionsEquiv_apply]
  rfl

/-- At the terminal object of the over-site, the original affine
dual section already is the normalized frame. -/
theorem dualOverIso_frame_evaluation_top {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    let R := X.ringCatSheaf
    let d := Dual.SheafOfModules.dualOverIsoOfIso R M U e
    d.hom.val.app (op (Over.mk (𝟙 U))) e.hom = (1 : R.obj.obj (op U)) := by
  dsimp only
  have h := dualOverIso_frame_evaluation M U e (Over.mk (𝟙 U))
  have he : (Dual.SheafOfModules.restrictOverTrivialization X.ringCatSheaf M U e (Over.mk (𝟙 U))).hom =
      e.hom := by
    change Dual.SheafOfModules.dualRestrict X.ringCatSheaf M (𝟙 (op U)) e.hom = e.hom
    exact Dual.SheafOfModules.dualRestrict_id X.ringCatSheaf M (op U) e.hom
  exact (congrArg (fun p => (Dual.SheafOfModules.dualOverIsoOfIso X.ringCatSheaf M U e).hom.val.app
    (op (Over.mk (𝟙 U))) p) he).symm.trans h

#print axioms dualOverIso_frame_evaluation_top

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
