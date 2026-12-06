import MumfordUpstream.CartierDualOverFrameEvaluation
import MumfordUpstream.CartierTensorOnOpenFrame
import MumfordUpstream.CartierOverFrameTop

/-! The actual inverse of a regular principal affine Cartier equation
is a normalized tensor frame for sections over that open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance affineDualTensorMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance affineDualTensorRingCommutative (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

variable {X E : Scheme.{0}} (c : E ⟶ X) [QuasiCompact c]

private abbrev I := SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev P := Dual.Scheme.Modules.dualObj (I c)

private theorem dualFrameSquaredTensor_bijective (M L : X.Modules) (U : X.Opens)
    (e : L.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    let P := Dual.Scheme.Modules.dualObj L
    let p : Γ(P,U) := e.hom
    Function.Bijective (fun x : Γ(M,U) =>
      TensorSections.tensorSection M (P ⊗ P) U x
        (TensorSections.tensorSection P P U p p)) := by
  dsimp only
  let P := Dual.Scheme.Modules.dualObj L
  let p : Γ(P,U) := e.hom
  let u : P.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
    Dual.SheafOfModules.dualOverIsoOfIso X.ringCatSheaf L U e
  let F := FrameSections.restrictTrivializationOfOverIso P U u
  have hp : u.hom.val.app (op (Over.mk (𝟙 U))) p = (1 : Γ(X,U)) :=
    dualOverIso_frame_evaluation_top L U e
  have hs := restrictFrame_top_of_overCoefficient P U u p hp
  exact tensorSection_bijective_of_restrictTopSquaredFrame M P U F p hs

#print axioms dualFrameSquaredTensor_bijective

/-- Tensoring with the square of the actual normalized inverse
equation gives a bijection on sections of every module on this open. -/
theorem affineCartierNormalizedDual_squaredTensor_bijective (M : X.Modules)
    (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t) :
    let p : Γ(P c,U.1) := affineCartierNormalizedDual c U t hI ht
    Function.Bijective (fun x : Γ(M,U.1) =>
      TensorSections.tensorSection M ((P c) ⊗ (P c)) U.1 x
        (TensorSections.tensorSection (P c) (P c) U.1 p p)) := by
  dsimp only
  let p : (I c).over U.1 ⟶ SheafOfModules.unit (X.ringCatSheaf.over U.1) :=
    affineCartierNormalizedDual c U t hI ht
  let hp : IsIso p := affineCartierNormalizedDual_isIso c U t hI ht
  exact dualFrameSquaredTensor_bijective M (I c) U.1 (@asIso _ _ _ _ p hp)

#print axioms affineCartierNormalizedDual_squaredTensor_bijective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
