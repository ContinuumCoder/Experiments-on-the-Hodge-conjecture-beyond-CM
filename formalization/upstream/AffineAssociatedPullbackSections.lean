import MumfordUpstream.AffinePullbackGlobalSection

/-! Global-section readout for the affine extension-of-scalars
comparison, with arbitrary affine modules. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {A B : CommRingCat.{0}} (f : A ⟶ B)

private abbrev P := Scheme.Modules.pullback (Spec.map f)
private abbrev ΓA := moduleSpecΓFunctor (R := A)
private abbrev ΓB := moduleSpecΓFunctor (R := B)
private abbrev TA := tilde.functor A
private abbrev TB := tilde.functor B
private abbrev M' (M : ModuleCat A) := (ModuleCat.extendScalars f.hom).obj M

/-- The affine comparison on actual sections is the extension
of scalars of the specified module map. -/
theorem affineAssociatedPullback_section
    {M : ModuleCat A} {N : ModuleCat B} {X : (Spec A).Modules} {Y : (Spec B).Modules}
    (F : (TA (A := A)).obj M ≅ X) (G : (TB (B := B)).obj N ≅ Y)
    (a : M ⟶ ΓA.obj X) (b : N ⟶ ΓB.obj Y) (E : M' f M ≅ N)
    (hF : F.hom = TA.map a ≫ X.fromTildeΓ)
    (hG : G.hom = TB.map b ≫ Y.fromTildeΓ) (m : M) :
    ΓB.map (presentedPullbackIso f F G E).hom
      (affineModuleSectionPullback f X (a m)) =
    b (E.hom (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom (X := M) m)) := by
  let u := (tilde.adjunction (R := A)).unit.app M m
  let v := ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom (X := M) m
  have ha : ΓA.map F.hom u = a m := by
    rw [hF]
    exact affineTildeSectionMap_unit a m
  have hb : ΓB.map G.hom ((tilde.adjunction (R := B)).unit.app N (E.hom v)) = b (E.hom v) := by
    rw [hG]
    exact affineTildeSectionMap_unit b (E.hom v)
  have h := ConcreteCategory.congr_hom (presentedPullbackIso_sections f F G E) m
  change ΓB.map (presentedPullbackIso f F G E).hom
    (affineModuleSectionPullback f X (ΓA.map F.hom u)) =
      ΓB.map G.hom ((tilde.adjunction (R := B)).unit.app N (E.hom v)) at h
  rw [ha, hb] at h
  exact h

/-- The specified affine module isomorphisms are the adjoints of the
readout isomorphisms on global sections. -/
theorem affineAssociatedPullback_ofGlobalSections_section
    {M : ModuleCat A} {N : ModuleCat B} {X : (Spec A).Modules} {Y : (Spec B).Modules}
    [IsIso X.fromTildeΓ] [IsIso Y.fromTildeΓ]
    (a : M ≅ ΓA.obj X) (b : N ≅ ΓB.obj Y) (E : M' f M ≅ N) (m : M) :
    let F := TA.mapIso a ≪≫ asIso X.fromTildeΓ
    let G := TB.mapIso b ≪≫ asIso Y.fromTildeΓ
    ΓB.map (presentedPullbackIso f F G E).hom
      (affineModuleSectionPullback f X (a.hom m)) =
    b.hom (E.hom (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom (X := M) m)) :=
  affineAssociatedPullback_section f _ _ a.hom b.hom E rfl rfl m

/-- Readout of an affine module isomorphism induced by a map of its
associated modules. -/
theorem affineAssociatedIso_section
    {M N : ModuleCat A} {X Y : (Spec A).Modules} [IsIso X.fromTildeΓ] [IsIso Y.fromTildeΓ]
    (a : M ≅ ΓA.obj X) (b : N ≅ ΓA.obj Y) (E : M ≅ N) (m : M) :
    let F := TA.mapIso a ≪≫ asIso X.fromTildeΓ
    let G := TA.mapIso b ≪≫ asIso Y.fromTildeΓ
    ΓA.map (F.symm ≪≫ TA.mapIso E ≪≫ G).hom (a.hom m) = b.hom (E.hom m) := by
  intro F G
  let adj := tilde.adjunction (R := A)
  let p := adj.unit.app M m
  have ha : ΓA.map F.hom p = a.hom m := affineTildeSectionMap_unit a.hom m
  have h₁ : ΓA.map F.inv (a.hom m) = p := by
    rw [← ha, ← ConcreteCategory.comp_apply, ← Functor.map_comp, F.hom_inv_id]
    exact ConcreteCategory.congr_hom (ΓA.map_id (TA.obj M)) p
  have h₂ : ΓA.map (TA.map E.hom) p = adj.unit.app N (E.hom m) :=
    (ConcreteCategory.congr_hom (adj.unit.naturality E.hom) m).symm
  have hb : ΓA.map G.hom (adj.unit.app N (E.hom m)) = b.hom (E.hom m) :=
    affineTildeSectionMap_unit b.hom (E.hom m)
  change ΓA.map (F.inv ≫ TA.map E.hom ≫ G.hom) (a.hom m) = b.hom (E.hom m)
  simp only [Functor.map_comp, ConcreteCategory.comp_apply, h₁, h₂, hb]

#print axioms affineAssociatedPullback_section
#print axioms affineAssociatedPullback_ofGlobalSections_section
#print axioms affineAssociatedIso_section

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
