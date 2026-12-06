import MumfordUpstream.CubicProjectiveTensorUnit

/-! Tensoring with two copies of a normalized Cartier dual frame
identifies the actual modules of sections before and after twisting. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.CubicProjectiveTensorUnit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance cartierTensorFrameMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev O (X : Scheme.{0}) := Invertible.Scheme.Modules.unitObj X

/-- A section normalized to one in a given line trivialization gives
an actual bijection of sections by tensoring with that section. -/
theorem tensorSection_bijective_of_frame {X : Scheme.{0}} (M P : X.Modules)
    (U : X.Opens) (e : P ≅ O X) (p : Γ(P,U))
    (hp : e.hom.val.app (op U) p = (1 : Γ(X,U))) :
    Function.Bijective (fun x : Γ(M,U) => TensorSections.tensorSection M P U x p) := by
  let E := (Iso.refl M ⊗ᵢ e) ≪≫ tensorStructureUnitIso M
  let T : Γ(M,U) → Γ(M ⊗ P,U) := fun x => TensorSections.tensorSection M P U x p
  have hE (x : Γ(M,U)) : E.hom.val.app (op U) (T x) = x := by
    change (tensorStructureUnitIso M).hom.val.app (op U)
      (((𝟙 M) ⊗ₘ e.hom).val.app (op U) (TensorSections.tensorSection M P U x p)) = x
    rw [TensorFrameSections.tensorSection_map, hp]
    exact tensorStructureUnitIso_pure_section M U x
  have hInv (x : Γ(M,U)) : E.inv.val.app (op U) x = T x := by
    exact (congrArg (E.inv.val.app (op U)) (hE x).symm).trans
      (congrArg (fun f => f.val.app (op U) (T x)) E.hom_inv_id)
  change Function.Bijective T
  have h : T = E.inv.val.app (op U) := funext (fun x => (hInv x).symm)
  rw [h]
  refine ⟨fun x y h => ?_, fun y => ⟨E.hom.val.app (op U) y, ?_⟩⟩
  · have hx := congrArg (fun f => f.val.app (op U) x) E.inv_hom_id
    have hy := congrArg (fun f => f.val.app (op U) y) E.inv_hom_id
    exact hx.symm.trans ((congrArg (E.hom.val.app (op U)) h).trans hy)
  · exact congrArg (fun f => f.val.app (op U) y) E.hom_inv_id

/-- The same bijection for the square of the frame, in the literal
double-pole tensor used by the conormal logarithmic module. -/
theorem tensorSection_bijective_of_squared_frame {X : Scheme.{0}} (M P : X.Modules)
    (U : X.Opens) (e : P ≅ O X) (p : Γ(P,U))
    (hp : e.hom.val.app (op U) p = (1 : Γ(X,U))) :
    Function.Bijective (fun x : Γ(M,U) => TensorSections.tensorSection M (P ⊗ P) U x
      (TensorSections.tensorSection P P U p p)) := by
  let E := (e ⊗ᵢ e) ≪≫ tensorStructureUnitIso (O X)
  apply tensorSection_bijective_of_frame M (P ⊗ P) U E
  change (tensorStructureUnitIso (O X)).hom.val.app (op U)
    ((e.hom ⊗ₘ e.hom).val.app (op U) (TensorSections.tensorSection P P U p p)) = _
  simp only [TensorFrameSections.tensorSection_map, hp]
  exact tensorStructureUnitIso_pure_section (O X) U (1 : Γ(X,U))

#print axioms tensorSection_bijective_of_frame
#print axioms tensorSection_bijective_of_squared_frame

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
