import OAI.AlgebraicGeometry.SheafCohomology.Projective.FrameSectionComparison

/-! The coefficient one of a section on the terminal object of an
over-site is preserved by viewing it on the corresponding open scheme. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

local instance overFrameTopCommutative (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

theorem restrictFrame_top_of_overCoefficient {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (u : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) (t : Γ(M,U))
    (ht : u.hom.val.app (op (Over.mk (𝟙 U))) t = (1 : Γ(X,U))) :
    let e := FrameSections.restrictTrivializationOfOverIso M U u
    e.hom.val.app (op (⊤ : U.toScheme.Opens))
      (M.val.map (eqToHom U.ι_image_top).op t) = (1 : Γ(U.toScheme,⊤)) := by
  dsimp only
  let V := U.overEquivalence.symm.functor.obj (⊤ : U.toScheme.Opens)
  let k : V ⟶ Over.mk (𝟙 U) := Over.mkIdTerminal.from V
  let s : (M.restrict U.ι).val.obj (op (⊤ : U.toScheme.Opens)) :=
    M.val.map (eqToHom U.ι_image_top).op t
  have hTop := FrameSectionComparison.restrictTrivializationOfOverIso_hom_top_apply M U u s
  have h' : ((Scheme.Modules.overFunctorEquiv U).inv.app M).val.app (op ⊤) s =
      (M.over U).val.map k.op t := by
    let V₀ := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
    let φ : op U ⟶ op V₀ := (eqToHom U.ι_image_top).op
    let ψ : op U ⟶ op V₀ := k.left.op
    change M.val.map φ t = M.val.map ψ t
    exact congrArg (fun (j : op U ⟶ op V₀) => M.val.map j t) (Subsingleton.elim φ ψ)
  have hn := PresheafOfModules.naturality_apply u.hom.val k.op t
  have h₁ : u.hom.val.app (op V) ((M.over U).val.map k.op t) =
      (X.ringCatSheaf.over U).obj.map k.op (1 : Γ(X,U)) :=
    hn.trans (congrArg ((X.ringCatSheaf.over U).obj.map k.op) ht)
  have hone : (X.ringCatSheaf.over U).obj.map k.op (1 : Γ(X,U)) = 1 :=
    map_one ((X.ringCatSheaf.over U).obj.map k.op).hom
  exact hTop.trans ((congrArg (u.hom.val.app (op V)) h').trans (h₁.trans hone))

#print axioms restrictFrame_top_of_overCoefficient

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
