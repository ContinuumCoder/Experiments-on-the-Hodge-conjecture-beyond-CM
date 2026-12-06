import MumfordUpstream.AffinePullbackGlobalSection
import OAI.AlgebraicGeometry.Divisors.LineBundles.Module.PullbackSquareSections

/-! Sections on an affine open are the global sections of the
pullback along its canonical map from the spectrum of its sections. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Module.OpenPullbackSections.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Module.SectionPullbackComposition.BundleCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000

variable {X : Scheme.{0}} (U : X.affineOpens) (M : X.Modules)

private abbrev A := Γ(X,U.1)
private abbrev i := U.2.fromSpec
private abbrev hTop : (⊤ : (Spec (A U)).Opens) ≤ (i U) ⁻¹ᵁ U.1 :=
  U.2.fromSpec_preimage_self.ge

/-- The scheme-theoretic pullback of a section on this affine open
is linear over its original ring of sections. -/
def affineOpenModuleSectionPullback :
    Γ(M,U.1) →ₗ[A U] (moduleSpecΓFunctor (R := A U)).obj ((Scheme.Modules.pullback (i U)).obj M) where
  toFun := moduleSectionPullbackToOpen (i U) M U.1 ⊤ (hTop U)
  map_add' := by
    intro x y
    unfold moduleSectionPullbackToOpen
    rw [map_add, map_add]
  map_smul' := by
    intro r x
    let i := i U
    let W := i ⁻¹ᵁ U.1
    let P := (Scheme.Modules.pullback i).obj M
    let p := P.presheaf.map (homOfLE (hTop U)).op
    let s : Γ(P, W) := moduleSectionPullbackOnOpen i M U.1 x
    have hApp : i.appLE U.1 ⊤ (hTop U) = (Scheme.ΓSpecIso (A U)).inv := by
      rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc]
      rfl
    change p (moduleSectionPullbackOnOpen i M U.1 (r • x)) =
      (Scheme.ΓSpecIso (A U)).inv r • p s
    rw [moduleSectionPullbackOnOpen_smul]
    have hp : p (i.app U.1 r • s) = (i.appLE U.1 ⊤ (hTop U)) r • p s := by
      have h := P.val.map_smul (homOfLE (hTop U)).op (i.app U.1 r) s
      exact h
    exact hp.trans (congrArg (fun t => t r • p s) hApp)

theorem affineOpenModuleSectionPullback_bijective :
    Function.Bijective (affineOpenModuleSectionPullback U M) := by
  let f := i U
  let W := f ⁻¹ᵁ U.1
  let P := (Scheme.Modules.pullback f).obj M
  have hW : f ''ᵁ W = U.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, U.2.opensRange_fromSpec, inf_idem]
  let p := M.presheaf.map (homOfLE (f.image_preimage_le U.1)).op
  have hp : IsIso p := by
    have he : (homOfLE (f.image_preimage_le U.1) : (f ''ᵁ W) ⟶ U.1) = eqToHom hW :=
      Subsingleton.elim _ _
    change IsIso (M.presheaf.map (homOfLE (f.image_preimage_le U.1)).op)
    rw [he]
    infer_instance
  let e := (Scheme.Modules.restrictFunctorIsoPullback f).app M
  have hu : Function.Bijective (moduleSectionPullbackOnOpen f M U.1) := by
    have he := (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp
      (ConcreteCategory.bijective_of_isIso p)
    exact (funext (moduleOpenPullbackIso_section f M U.1)) ▸ he
  let r := P.presheaf.map (homOfLE (hTop U)).op
  have hr : IsIso r := by
    have ht : (homOfLE (hTop U) : (⊤ : (Spec (A U)).Opens) ⟶ W) =
        eqToHom U.2.fromSpec_preimage_self.symm := Subsingleton.elim _ _
    change IsIso (P.presheaf.map (homOfLE (hTop U)).op)
    rw [ht]
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso r).comp hu

/-- The canonical actual affine-open pullback gives the specified
module isomorphism on sections. -/
def affineOpenModulePullbackSectionsIso :
    ModuleCat.of (A U) Γ(M,U.1) ≅ (moduleSpecΓFunctor (R := A U)).obj
      ((Scheme.Modules.pullback (i U)).obj M) :=
  (LinearEquiv.ofBijective (affineOpenModuleSectionPullback U M)
    (affineOpenModuleSectionPullback_bijective U M)).toModuleIso

theorem affineOpenModuleSectionPullback_naturality {L N : X.Modules} (m : L ⟶ N) (s : Γ(L,U.1)) :
    (moduleSpecΓFunctor (R := A U)).map ((Scheme.Modules.pullback (i U)).map m)
      (affineOpenModuleSectionPullback U L s) =
    affineOpenModuleSectionPullback U N (m.app U.1 s) := by
  let f := i U
  let v := homOfLE (hTop U)
  let x := moduleSectionPullbackOnOpen f L U.1 s
  let k := (Scheme.Modules.pullback f).map m
  have h := ConcreteCategory.congr_hom (k.mapPresheaf.naturality v.op) x
  change k.app ⊤ (((Scheme.Modules.pullback f).obj L).presheaf.map v.op x) =
    ((Scheme.Modules.pullback f).obj N).presheaf.map v.op (k.app (f ⁻¹ᵁ U.1) x) at h
  have h' := moduleSectionPullbackOnOpen_naturality f m U.1 s
  exact h.trans (congrArg (((Scheme.Modules.pullback f).obj N).presheaf.map v.op) h')

#print axioms affineOpenModulePullbackSectionsIso
#print axioms affineOpenModuleSectionPullback_naturality

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
