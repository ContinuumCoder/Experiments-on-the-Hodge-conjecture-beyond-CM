import MumfordUpstream.ConormalPresheafPullback
import OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorGeneral

/-! Native section values of the canonical conormal kernel pullback. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {X Y : Over complexBase} {E E' : Scheme.{0}}
  (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
  (h : g ≫ c = d ≫ f.left) (q : ℕ)

private abbrev K {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  kernel (conormalWedgePresheaf Z i q)
private abbrev adj (Z : Over complexBase) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
private abbrev S {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj (K i q)

/-- The canonical map takes the pullback of a sheafified section
to the sheafification of the literal pullback of the section. -/
theorem conormalKernelSheafPullback_native (U : Y.left.Opens) (w : (K c q).obj (op U)) :
    (conormalKernelSheafPullback c d f g h q).val.app (op (f.left ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app (S c q)).val.app (op U)
        (((adj Y).unit.app (K c q)).app (op U) w)) =
      ((adj X).unit.app (K d q)).app (op (f.left ⁻¹ᵁ U))
        ((conormalKernelPresheafToPushforward c d f g h q).app (op U) w) := by
  let V := op (f.left ⁻¹ᵁ U)
  let W := K c q
  let W' := K d q
  let e := SheafOfModules.sheafificationCompPullback f.left.toRingCatSheafHom
  let pb := PresheafOfModules.pullbackPushforwardAdjunction f.left.toRingCatSheafHom.hom
  let r := conormalKernelPresheafToPushforward c d f g h q
  let m := (pb.homEquiv W W').symm r
  let LX := PresheafOfModules.sheafification (𝟙 X.left.ringCatSheaf.obj)
  let w₀ := ((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app (S c q)).val.app (op U)
    (((adj Y).unit.app W).app (op U) w)
  let w₁ := (pb.unit.app W).app (op U) w
  have hu : (e.hom.app W).val.app V w₀ =
      ((adj X).unit.app _).app V w₁ :=
    PullbackTensorGeneral.Scheme.Modules.sheafificationCompPullback_hom_unit_app_apply f.left W U w
  have hr : m.app V w₁ = r.app (op U) w := by
    have hm : pb.unit.app W ≫ (PresheafOfModules.pushforward f.left.toRingCatSheafHom.hom).map m = r :=
      (pb.homEquiv W W').apply_symm_apply r
    exact congrArg (fun j => j.app (op U) w) hm
  change (LX.map m).val.app V ((e.hom.app W).val.app V w₀) =
    ((adj X).unit.app W').app V (r.app (op U) w)
  rw [hu]
  have hn := congrArg (fun j => j.app V w₁) ((adj X).unit.naturality m)
  change ((adj X).unit.app W').app V (m.app V w₁) =
    (LX.map m).val.app V (((adj X).unit.app _).app V w₁) at hn
  exact hn.symm.trans (congrArg (((adj X).unit.app W').app V) hr)

#print axioms conormalKernelSheafPullback_native

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
