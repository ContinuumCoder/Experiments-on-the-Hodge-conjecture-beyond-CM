import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases

/-! A section coefficient on an ambient open is the same coefficient
of the corresponding top-open section on that open subscheme. -/

namespace MumfordUpstream.AmbientOpenSectionFrame

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def openSectionFrame {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (f : Γ(M,U) →ₗ[Γ(X,U)] Γ(X,U)) :
    Γ(M.restrict U.ι,⊤) →ₗ[Γ(U.toScheme,⊤)] Γ(U.toScheme,⊤) where
  toFun x := U.topIso.inv (f ((moduleRestrictTopIso M U).hom x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' r x := by
    change U.topIso.inv (f ((moduleRestrictTopIso M U).hom (r • x))) = _
    rw [moduleRestrictTopIso_smul M U r x,map_smul]
    change U.topIso.inv (U.topIso.hom r * f ((moduleRestrictTopIso M U).hom x)) = _
    rw [map_mul]
    have hr := ConcreteCategory.congr_hom U.topIso.hom_inv_id r
    change U.topIso.inv (U.topIso.hom r) = r at hr
    rw [hr]
    rfl

def topSectionToRestricted {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (x : Γ(M,⊤)) :
    Γ(M.restrict U.ι,⊤) :=
  (moduleRestrictTopIso M U).inv (M.val.map (homOfLE le_top).op x)

theorem openSectionFrame_of_global {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (f : Γ(M,U) →ₗ[Γ(X,U)] Γ(X,U)) (x : Γ(M,⊤)) :
    openSectionFrame M U f (topSectionToRestricted M U x) =
      U.topIso.inv (f (M.val.map (homOfLE le_top).op x)) := by
  have h := ConcreteCategory.congr_hom (moduleRestrictTopIso M U).inv_hom_id
    (M.val.map (homOfLE le_top).op x)
  exact congrArg (fun z => U.topIso.inv (f z)) h

theorem topSectionToRestricted_natural {X : Scheme.{0}} {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) (x : Γ(M,⊤)) :
    ((Scheme.Modules.restrictFunctor U.ι).map f).app ⊤ (topSectionToRestricted M U x) =
      topSectionToRestricted N U (f.app ⊤ x) := by
  let e := (eqToHom U.ι_image_top).op
  let a := (homOfLE (le_top : U ≤ (⊤ : X.Opens))).op
  have h := PresheafOfModules.naturality_apply f.val e (M.val.map a x)
  have h' := PresheafOfModules.naturality_apply f.val a x
  change f.val.app (op (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) (M.val.map e (M.val.map a x)) = _
  exact h.trans (congrArg (N.val.map e) h')

#print axioms openSectionFrame
#print axioms topSectionToRestricted_natural

end
end MumfordUpstream.AmbientOpenSectionFrame
