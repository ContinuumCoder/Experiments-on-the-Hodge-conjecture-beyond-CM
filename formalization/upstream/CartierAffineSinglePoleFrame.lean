import MumfordUpstream.CartierAffineDualTensorBijection

/-! The single-pole tensor on an actual affine Cartier chart has its
normalized inverse equation as a frame. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.CubicProjectiveOpenTensorSections

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance affineSinglePoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance affineSinglePoleRingCommutative (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

private theorem tensorSection_bijective_of_open_frame {X Y : Scheme.{0}}
    (f : Y ⟶ X) [IsOpenImmersion f] (M P : X.Modules) (U : Y.Opens)
    (e : P.restrict f ≅ Invertible.Scheme.Modules.unitObj Y) (p : Γ(P.restrict f,U))
    (hp : e.hom.val.app (op U) p = (1 : Γ(Y,U))) :
    Function.Bijective (fun x : Γ(M,f ''ᵁ U) =>
      TensorSections.tensorSection M P (f ''ᵁ U) x p) := by
  let E := restrictTensorSectionIso f M P
  let t := SheafOfModules.evaluation Y.ringCatSheaf (op U)
  have hE : Function.Bijective (E.inv.val.app (op U)) :=
    ConcreteCategory.bijective_of_isIso (t.mapIso E).inv
  let T : Γ(M.restrict f,U) → Γ(M.restrict f ⊗ P.restrict f,U) := fun x =>
    TensorSections.tensorSection (M.restrict f) (P.restrict f) U x p
  have hT : Function.Bijective T := tensorSection_bijective_of_frame _ _ U e p hp
  have he : (fun x : Γ(M,f ''ᵁ U) => TensorSections.tensorSection M P (f ''ᵁ U) x p) =
      E.inv.val.app (op U) ∘ T :=
    funext (fun x => (restrictTensorSectionIso_inv_pure f M P U x p).symm)
  exact he.symm ▸ hE.comp hT

private theorem tensorSection_transport_single_bijective {X : Scheme.{0}} (M P : X.Modules)
    {U V : X.Opens} (h : V = U) (p : Γ(P,U)) :
    Function.Bijective (fun x : Γ(M,V) =>
      TensorSections.tensorSection M P V x (P.val.map (eqToHom h).op p)) →
    Function.Bijective (fun x : Γ(M,U) => TensorSections.tensorSection M P U x p) := by
  subst V
  have hp : P.val.map (eqToHom (rfl : U = U)).op p = p := by
    change P.val.map (𝟙 (op U)) p = p
    exact ConcreteCategory.congr_hom (P.val.map_id (op U)) p
  intro h
  rw [hp] at h
  exact h

private theorem tensorSection_bijective_of_restrictTopFrame {X : Scheme.{0}} (M P : X.Modules)
    (U : X.Opens) (e : P.restrict U.ι ≅ Invertible.Scheme.Modules.unitObj U.toScheme) (p : Γ(P,U))
    (hp : e.hom.val.app (op (⊤ : U.toScheme.Opens))
      (P.val.map (eqToHom U.ι_image_top).op p) = (1 : Γ(U.toScheme,⊤))) :
    Function.Bijective (fun x : Γ(M,U) => TensorSections.tensorSection M P U x p) := by
  apply tensorSection_transport_single_bijective M P U.ι_image_top p
  exact tensorSection_bijective_of_open_frame U.ι M P ⊤ e
    (P.val.map (eqToHom U.ι_image_top).op p) hp

/-- Tensoring with the actual normalized inverse equation gives a
bijection on sections of every module on the affine open. -/
theorem affineCartierNormalizedDual_tensor_bijective {X E : Scheme.{0}} (c : E ⟶ X) [QuasiCompact c]
    (M : X.Modules) (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t) :
    let P := Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
    let p : Γ(P,U.1) := affineCartierNormalizedDual c U t hI ht
    Function.Bijective (fun x : Γ(M,U.1) => TensorSections.tensorSection M P U.1 x p) := by
  dsimp only
  let L := SchemeIdealModule.BundleCycles.schemeIdealModule c
  let P := Dual.Scheme.Modules.dualObj L
  let p : (L.over U.1) ⟶ SheafOfModules.unit (X.ringCatSheaf.over U.1) :=
    affineCartierNormalizedDual c U t hI ht
  let hp : IsIso p := affineCartierNormalizedDual_isIso c U t hI ht
  let e := @asIso _ _ _ _ p hp
  let u : P.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1) :=
    Dual.SheafOfModules.dualOverIsoOfIso X.ringCatSheaf L U.1 e
  let F := FrameSections.restrictTrivializationOfOverIso P U.1 u
  have he : u.hom.val.app (op (Over.mk (𝟙 U.1))) p = (1 : Γ(X,U.1)) :=
    dualOverIso_frame_evaluation_top L U.1 e
  have hs := restrictFrame_top_of_overCoefficient P U.1 u p he
  exact tensorSection_bijective_of_restrictTopFrame M P U.1 F p hs

#print axioms affineCartierNormalizedDual_tensor_bijective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
