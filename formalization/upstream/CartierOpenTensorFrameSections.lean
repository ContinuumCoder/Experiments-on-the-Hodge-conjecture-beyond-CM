import MumfordUpstream.CartierTensorFrameSections
import MumfordUpstream.CubicProjectiveOpenTensorSections

/-! A normalized frame over an actual open subscheme gives the
section-level comparison for the double-pole twist on that open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.CubicProjectiveOpenTensorSections

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance cartierOpenTensorFrameMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev O (X : Scheme.{0}) := Invertible.Scheme.Modules.unitObj X

/-- Tensoring with two copies of the frame gives a bijection on the
actual ambient module sections over the image open. -/
theorem tensorSection_bijective_of_open_squaredFrame {X Y : Scheme.{0}}
    (f : Y ⟶ X) [IsOpenImmersion f] (M P : X.Modules) (U : Y.Opens)
    (e : P.restrict f ≅ O Y) (p : Γ(P.restrict f,U))
    (hp : e.hom.val.app (op U) p = (1 : Γ(Y,U))) :
    Function.Bijective (fun x : Γ(M,f ''ᵁ U) =>
      TensorSections.tensorSection M (P ⊗ P) (f ''ᵁ U) x
        (TensorSections.tensorSection P P (f ''ᵁ U) p p)) := by
  let F := M.restrict f
  let Q := P.restrict f
  let D := restrictTensorSectionIso f P P
  let E := restrictTensorSectionIso f M (P ⊗ P)
  let J := E ≪≫ (Iso.refl F ⊗ᵢ D)
  let τ := SheafOfModules.evaluation Y.ringCatSheaf (op U)
  have hJ : Function.Bijective (J.inv.val.app (op U)) :=
    ConcreteCategory.bijective_of_isIso (τ.mapIso J).inv
  let T : Γ(F,U) → Γ(F ⊗ (Q ⊗ Q),U) := fun x =>
    TensorSections.tensorSection F (Q ⊗ Q) U x (TensorSections.tensorSection Q Q U p p)
  have hT : Function.Bijective T := tensorSection_bijective_of_squared_frame F Q U e p hp
  have he (x : Γ(F,U)) : J.inv.val.app (op U) (T x) =
      TensorSections.tensorSection M (P ⊗ P) (f ''ᵁ U) x (TensorSections.tensorSection P P (f ''ᵁ U) p p) := by
    change E.inv.val.app (op U)
      (((𝟙 F) ⊗ₘ D.inv).val.app (op U) (TensorSections.tensorSection F (Q ⊗ Q) U x
        (TensorSections.tensorSection Q Q U p p))) = _
    rw [TensorFrameSections.tensorSection_map]
    have hD := restrictTensorSectionIso_inv_pure f P P U p p
    change D.inv.val.app (op U) (TensorSections.tensorSection Q Q U p p) = _ at hD
    rw [hD]
    exact restrictTensorSectionIso_inv_pure f M (P ⊗ P) U x
      (TensorSections.tensorSection P P (f ''ᵁ U) p p)
  have HF : (fun x : Γ(M,f ''ᵁ U) => TensorSections.tensorSection M (P ⊗ P) (f ''ᵁ U) x
      (TensorSections.tensorSection P P (f ''ᵁ U) p p)) = J.inv.val.app (op U) ∘ T :=
    funext (fun x => (he x).symm)
  rw [HF]
  exact hJ.comp hT

#print axioms tensorSection_bijective_of_open_squaredFrame

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
