import MumfordUpstream.AffineOpenPullbackSectionsIso

/-! The canonical affine module presentations of a pullback square
give the literal pullback operation on sections. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Module.OpenPullbackSections.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Module.PullbackSquareSections.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Module.SectionPullbackComposition.BundleCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

private theorem affineModuleSectionPullback_eq_toOpen {A B : CommRingCat.{0}} (u : A ⟶ B)
    (M : (Spec A).Modules) (s : (moduleSpecΓFunctor (R := A)).obj M) :
    affineModuleSectionPullback u M s =
      moduleSectionPullbackToOpen (Spec.map u) M ⊤ ⊤ (fun _ _ => trivial) s := by
  change ((affinePullbackSections u).app M) s = _
  rw [affinePullbackSections_app]
  let f := Spec.map u
  let P := (Scheme.Modules.pullback f).obj M
  let W : (Spec B).Opens := f ⁻¹ᵁ ⊤
  let g : (⊤ : (Spec B).Opens) ⟶ W := homOfLE (fun _ _ => trivial)
  let x := moduleSectionPullbackOnOpen f M ⊤ s
  change (pushforwardTopIso u P).hom x = P.presheaf.map g.op x
  have hg : g = 𝟙 (⊤ : (Spec B).Opens) := Subsingleton.elim _ _
  have hmap : P.presheaf.map g.op x = x := by
    rw [hg, op_id]
    exact ConcreteCategory.congr_hom (P.presheaf.map_id (op ⊤)) x
  suffices h : (pushforwardTopIso u P).hom x = x from h.trans hmap.symm
  simp [pushforwardTopIso, pushforwardCompModulesSpecToSheafIso,
    SheafOfModules.pushforwardCompForgetToSheafModuleCat, Scheme.Modules.sheafComposePushforwardComp,
    ModuleCat.restrictScalarsComp'App, ModuleCat.restrictScalarsComp] <;> rfl

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens)
  (hV : V.1 ≤ f ⁻¹ᵁ U.1) (M : Y.Modules)

private abbrev A := Γ(Y,U.1)
private abbrev B := Γ(X,V.1)
private abbrev i := U.2.fromSpec
private abbrev e := V.2.fromSpec
private abbrev u := f.appLE U.1 V.1 hV
private abbrev j := Spec.map (u f U V hV)

/-- The comparison of pullback in the affine-open square is the
literal comparison on pulled-back sections. -/
theorem affineOpenModulePullbackSquare_section (s : Γ(M,U.1)) :
    let h : e V ≫ f = j f U V hV ≫ i U := (U.2.SpecMap_appLE_fromSpec f V.2 hV).symm
    (moduleSpecΓFunctor (R := B V)).map
      (modulePullbackSquareIso f (e V) (i U) (j f U V hV) h M).hom
      (affineOpenModuleSectionPullback V ((Scheme.Modules.pullback f).obj M)
        (moduleSectionPullbackToOpen f M U.1 V.1 hV s)) =
    affineModuleSectionPullback (u f U V hV) ((Scheme.Modules.pullback (i U)).obj M)
      (affineOpenModuleSectionPullback U M s) := by
  intro h
  let T : (Spec (B V)).Opens := ⊤
  let P := @Scheme.Modules.pullback.{0}
  let vi : (⊤ : (Spec (A U)).Opens) ≤ (i U) ⁻¹ᵁ U.1 := U.2.fromSpec_preimage_self.ge
  let ve : T ≤ (e V) ⁻¹ᵁ V.1 := V.2.fromSpec_preimage_self.ge
  let hq : T ≤ (e V ≫ f) ⁻¹ᵁ U.1 := fun x hx => hV (ve hx)
  let hj : T ≤ (j f U V hV ≫ i U) ⁻¹ᵁ U.1 := fun x _ => vi (show j f U V hV x ∈ ⊤ from trivial)
  let J := modulePullbackSquareIso f (e V) (i U) (j f U V hV) h M
  have h₀ := modulePullbackSquareIso_section f (e V) (i U) (j f U V hV) h M U.1 T hq hj s
  have hf₀ := moduleSectionPullbackToOpen_restrict_source (e V) ((P f).obj M)
    hV T ve (moduleSectionPullbackOnOpen f M U.1 s)
  have hg₀ := moduleSectionPullbackToOpen_restrict_source (j f U V hV) ((P (i U)).obj M)
    vi T (fun _ _ => trivial) (moduleSectionPullbackOnOpen (i U) M U.1 s)
  change J.hom.app T
      (moduleSectionPullbackToOpen (e V) ((P f).obj M) V.1 T ve
        (moduleSectionPullbackToOpen f M U.1 V.1 hV s)) =
    affineModuleSectionPullback (u f U V hV) ((P (i U)).obj M)
      (affineOpenModuleSectionPullback U M s)
  rw [affineModuleSectionPullback_eq_toOpen]
  exact (congrArg (J.hom.app T) hf₀).trans (h₀.trans hg₀.symm)

#print axioms affineOpenModulePullbackSquare_section

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
