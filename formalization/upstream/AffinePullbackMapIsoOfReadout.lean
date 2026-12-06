import MumfordUpstream.AffineAssociatedPullbackSections

/-! A map of affine pullbacks is determined by its values on
pullbacks of sections. This gives an isomorphism test using the
native extension-of-scalars module. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {A B : CommRingCat.{0}} (f : A ⟶ B)

private abbrev ΓA := moduleSpecΓFunctor (R := A)
private abbrev ΓB := moduleSpecΓFunctor (R := B)
private abbrev P := Scheme.Modules.pullback (Spec.map f)

private theorem affinePullbackReadout_eq (X : (Spec A).Modules) (Y : (Spec B).Modules)
    (m : (P f).obj X ⟶ Y) (x : ΓA.obj X) :
    (pushforwardTopIso f Y).hom
      (ΓA.map (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv X Y) m) x) =
    ΓB.map m (affineModuleSectionPullback f X x) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
  let ν := pushforwardTopNatIso f
  have hn := ν.hom.naturality m
  change ΓA.map ((Scheme.Modules.pushforward (Spec.map f)).map m) ≫ (pushforwardTopIso f Y).hom =
    (pushforwardTopIso f ((P f).obj X)).hom ≫
      (ModuleCat.restrictScalars f.hom).map (ΓB.map m) at hn
  have hu : (adj.homEquiv X Y) m = adj.unit.app X ≫ (Scheme.Modules.pushforward (Spec.map f)).map m :=
    adj.homEquiv_unit X Y m
  have he : ΓA.map ((adj.homEquiv X Y) m) ≫ (pushforwardTopIso f Y).hom =
      affineModuleSectionPullback f X ≫ (ModuleCat.restrictScalars f.hom).map (ΓB.map m) := by
    rw [hu, Functor.map_comp, Category.assoc, hn, ← Category.assoc]
    exact congrArg (· ≫ (ModuleCat.restrictScalars f.hom).map (ΓB.map m))
      (affinePullbackSections_app f X).symm
  exact ConcreteCategory.congr_hom he x

/-- If a map on actual affine module pullbacks has the same
section values as a specified scalar extension, it is an isomorphism. -/
theorem affinePullbackMap_isIso_of_readout {M : ModuleCat A} {N : ModuleCat B}
    {X : (Spec A).Modules} {Y : (Spec B).Modules} [IsIso X.fromTildeΓ] [IsIso Y.fromTildeΓ]
    (a : M ≅ ΓA.obj X) (b : N ≅ ΓB.obj Y)
    (E : (ModuleCat.extendScalars f.hom).obj M ≅ N) (m : (P f).obj X ⟶ Y)
    (h : ∀ w : M, ΓB.map m (affineModuleSectionPullback f X (a.hom w)) =
      b.hom (E.hom (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom (X := M) w))) :
    IsIso m := by
  let F := (tilde.functor A).mapIso a ≪≫ asIso X.fromTildeΓ
  let G := (tilde.functor B).mapIso b ≪≫ asIso Y.fromTildeΓ
  let e := presentedPullbackIso f F G E
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
  have hm : m = e.hom := by
    apply (adj.homEquiv X Y).injective
    apply hom_ext_of_sections (inferInstanceAs (IsIso X.fromTildeΓ))
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso a.hom).surjective x
    apply (ConcreteCategory.bijective_of_isIso (pushforwardTopIso f Y).hom).injective
    rw [affinePullbackReadout_eq, affinePullbackReadout_eq, h]
    exact (affineAssociatedPullback_ofGlobalSections_section f a b E w).symm
  rw [hm]
  infer_instance

#print axioms affinePullbackMap_isIso_of_readout

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
