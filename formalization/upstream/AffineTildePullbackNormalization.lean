import MumfordUpstream.AffineTildePullback

/-! The affine pullback comparison sends an actual pulled-back
section to the pure tensor representing its extension of scalars. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A B : CommRingCat.{0}} (φ : A ⟶ B)

private abbrev p := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
private abbrev j := moduleSpecΓFunctor (R := A)
private abbrev k := moduleSpecΓFunctor (R := B)
private abbrev r := ModuleCat.restrictScalars φ.hom
private abbrev T (M : ModuleCat A) := (tilde.functor A).obj M

theorem pullbackTildeIso_units (M : ModuleCat A) :
    (((tilde.adjunction (R := A)).unit.app M ≫ (j (A := A)).map ((p φ).unit.app (T M))) ≫
      (pushforwardTopIso φ ((Scheme.Modules.pullback (Spec.map φ)).obj (T M))).hom) ≫
      (k (B := B) ⋙ r φ).map ((pullbackTildeIso φ).hom.app M) =
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (r φ).map ((tilde.adjunction (R := B)).unit.app ((ModuleCat.extendScalars φ.hom).obj M)) := by
  let a := tilde.adjunction (R := A)
  let b := tilde.adjunction (R := B)
  let c := ModuleCat.extendRestrictScalarsAdj φ.hom
  let h := pushforwardTopNatIso φ
  have hU := Adjunction.unit_leftAdjointUniq_hom_app ((a.comp (p φ)).ofNatIsoRight h) (c.comp b) M
  change ((a.comp (p φ)).unit.app M ≫ h.hom.app _) ≫
    (k (B := B) ⋙ r φ).map ((pullbackTildeIso φ).hom.app M) = (c.comp b).unit.app M at hU
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at hU
  exact hU

/-- On an individual module element the comparison reads the literal
pullback of its associated section as the tensor of that element with one. -/
theorem pullbackTildeIso_pureSection (M : ModuleCat A) (w : M) :
    let v := (tilde.adjunction (R := A)).unit.app M w
    let v' := (j (A := A)).map ((p φ).unit.app (T M)) v
    let v'' := (pushforwardTopIso φ ((Scheme.Modules.pullback (Spec.map φ)).obj (T M))).hom v'
    (k (B := B)).map ((pullbackTildeIso φ).hom.app M) v'' =
      (tilde.adjunction (R := B)).unit.app ((ModuleCat.extendScalars φ.hom).obj M)
        (ModuleCat.ExtendRestrictScalarsAdj.Unit.map φ.hom w) := by
  exact ConcreteCategory.congr_hom (pullbackTildeIso_units φ M) w

#print axioms pullbackTildeIso_pureSection

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
