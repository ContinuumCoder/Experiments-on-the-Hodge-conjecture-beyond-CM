import MumfordUpstream.AffineTildePullbackNormalization

/-! Pullback of a section through specified affine module presentations. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B : CommRingCat.{0}} (φ : A ⟶ B)

private abbrev Q := Scheme.Modules.pullback (Spec.map φ)
private abbrev P := Scheme.Modules.pushforward (Spec.map φ)
private abbrev J := moduleSpecΓFunctor (R := A)
private abbrev K := moduleSpecΓFunctor (R := B)
private abbrev R := ModuleCat.restrictScalars φ.hom
private abbrev S := ModuleCat.extendScalars φ.hom

/-- The natural map of affine global sections under actual scheme
pullback, with the target ring action restricted along the given map. -/
def affinePullbackSections :
    J (A := A) ⟶ Q φ ⋙ (K (B := B) ⋙ R φ) :=
  (J (A := A)).leftUnitor.inv ≫
    Functor.whiskerRight (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit (J (A := A)) ≫
    (Functor.associator (Q φ) (P φ) (J (A := A))).hom ≫
    Functor.whiskerLeft (Q φ) (pushforwardTopNatIso φ).hom

theorem affinePullbackSections_app (M : (Spec A).Modules) :
    (affinePullbackSections φ).app M =
      (J (A := A)).map ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M) ≫
        (pushforwardTopIso φ ((Q φ).obj M)).hom := by
  simp only [affinePullbackSections, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.leftUnitor_inv_app, Functor.associator_hom_app,
    Category.id_comp]
  rfl

variable {M : ModuleCat A} {N : ModuleCat B}
  {L : (Spec A).Modules} {T : (Spec B).Modules}

/-- Comparing a pullback with the associated sheaf of the extended
module, then replacing that module by an identified module. -/
def presentedPullbackIso
    (a : (tilde.functor A).obj M ≅ L) (b : (tilde.functor B).obj N ≅ T)
    (e : (S φ).obj M ≅ N) : (Q φ).obj L ≅ T :=
  (Q φ).mapIso a.symm ≪≫ (pullbackTildeIso φ).app M ≪≫
    (tilde.functor B).mapIso e ≪≫ b

/-- Under the actual comparison of a pair of affine presentations,
the pullback of a section is given by the scalar extension unit. -/
theorem presentedPullbackIso_sections
    (a : (tilde.functor A).obj M ≅ L) (b : (tilde.functor B).obj N ≅ T)
    (e : (S φ).obj M ≅ N) :
    (tilde.adjunction (R := A)).unit.app M ≫ (J (A := A)).map a.hom ≫
      (affinePullbackSections φ).app L ≫ (K (B := B) ⋙ R φ).map (presentedPullbackIso φ a b e).hom =
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (R φ).map (e.hom ≫ (tilde.adjunction (R := B)).unit.app N ≫ (K (B := B)).map b.hom) := by
  let F := K (B := B) ⋙ R φ
  let ξ := (tilde.adjunction (R := A)).unit.app M
  let η := (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M
  let d := (pullbackTildeIso φ).hom.app M
  let U := (tilde.adjunction (R := B)).unit
  let ν := affinePullbackSections φ
  have hNat : (J (A := A)).map a.hom ≫ ν.app L = ν.app _ ≫ F.map ((Q φ).map a.hom) :=
    ν.naturality a.hom
  have hComp : (Q φ).map a.hom ≫ (presentedPullbackIso φ a b e).hom =
      d ≫ (tilde.functor B).map e.hom ≫ b.hom := by
    change (Q φ).map a.hom ≫ (Q φ).map a.inv ≫ d ≫ (tilde.functor B).map e.hom ≫ b.hom = _
    rw [← Functor.map_comp_assoc, a.hom_inv_id, (Q φ).map_id]
    exact Category.id_comp _
  have hUnit : (ξ ≫ ν.app _) ≫ F.map d = η ≫ (R φ).map (U.app ((S φ).obj M)) := by
    rw [affinePullbackSections_app, ← Category.assoc ξ]
    exact pullbackTildeIso_units φ M
  have hEnd : (R φ).map (U.app ((S φ).obj M)) ≫ F.map ((tilde.functor B).map e.hom) =
      (R φ).map (e.hom ≫ U.app N) := by
    change (R φ).map (U.app ((S φ).obj M)) ≫
      (R φ).map ((K (B := B)).map ((tilde.functor B).map e.hom)) = _
    rw [← Functor.map_comp]
    exact congrArg ((R φ).map) (U.naturality e.hom).symm
  change ξ ≫ (J (A := A)).map a.hom ≫ ν.app L ≫ F.map (presentedPullbackIso φ a b e).hom = _
  calc
    _ = ξ ≫ ((J (A := A)).map a.hom ≫ ν.app L) ≫ F.map (presentedPullbackIso φ a b e).hom := by
      simp only [Category.assoc]
    _ = ξ ≫ ν.app _ ≫ F.map ((Q φ).map a.hom ≫ (presentedPullbackIso φ a b e).hom) := by
      rw [hNat, Functor.map_comp]
      simp only [Category.assoc]
    _ = ((ξ ≫ ν.app _) ≫ F.map d) ≫ F.map ((tilde.functor B).map e.hom) ≫ F.map b.hom := by
      rw [hComp, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
    _ = _ := by
      rw [hUnit, Category.assoc, ← Category.assoc ((R φ).map (U.app ((S φ).obj M))), hEnd]
      simp only [Functor.map_comp, Category.assoc]
      rfl

#print axioms presentedPullbackIso_sections

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
