import MumfordUpstream.OrdinaryAnalyticFormUnitNaturality
import MumfordUpstream.NativeHolomorphicSheafPullback

/-! The actual module realization of exterior forms agrees with the
ordinary additive de Rham comparison and native holomorphic pullback. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticPoleComplementMap MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000
set_option maxRecDepth 11500

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev T (Z : Over complexBase) := TopCat.of (schemeComplexPoints Z)
private abbrev F (Z : TopCat.{0}) := sheafCompose (Opens.grothendieckTopology Z) (forget₂ C B)
private abbrev P {T W : TopCat.{0}} (f : T ⟶ W) := TopCat.Sheaf.pushforward B f

private abbrev Ω (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf Z q
private abbrev Fh (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf Z)
private abbrev e (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  ModuleForget.holomorphicModuleSheafForgetIso (RegularSmoothness.NativeModel Z) (schemeComplexPoints Z) q

theorem ordinaryAnalyticFormUnit_forget (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom] (q : ℕ) :
    (SheafOfModules.toSheaf Y.left.ringCatSheaf).map (ordinaryAnalyticFormUnit Y q) ≫
        (P (Analytification.Base.analytificationMap Y)).map (e Y q).hom =
      (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso Y q).hom ≫
        (F Y.left.toTopCat).map ((Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap Y).f q) := by
  have h := Analytification.Term.algebraicToHolomorphicSheafMap_eq_analytificationUnit Y q
  refine (Eq.trans ?_ h.symm)
  let F₀ := SheafOfModules.toSheaf Y.left.ringCatSheaf
  let P₀ := P (Analytification.Base.analytificationMap Y)
  let A := StructureMorphism.holomorphicModuleAnalytificationAdjunction Y
  let π := StructureMorphism.holomorphicModuleDirectImage Y
  let η := A.unit.app (MumfordUpstream.AlgebraicExteriorModuleSheaf.exteriorModuleSheaf Y q)
  let o := (Analytification.Term.analytifiedExteriorHolomorphicIso Y q).hom
  let E := (e Y q).hom
  change F₀.map (η ≫ π.map o) ≫ P₀.map E = F₀.map η ≫ P₀.map ((Fh Y).map o ≫ E)
  rw [F₀.map_comp,Category.assoc,P₀.map_comp]
  rfl

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

private abbrev fAn := schemeComplexPointsFunctor.map f
private abbrev hf := OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map f ∞

theorem holomorphicExteriorToPushforward_forget (q : ℕ) :
    (Fh Y).map (holomorphicExteriorToPushforward f q) ≫ (P (fAn f)).map (e X q).hom =
      (e Y q).hom ≫ (F (T Y)).map ((holomorphicSheafDirectPullback (schemeComplexPoints.map f) (hf f)).f q) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  change (e X q).hom.hom.app (op (preimageOpen f U.unop))
      ((holomorphicExteriorToPushforward f q).val.app U x) =
    ((holomorphicSheafDirectPullback (schemeComplexPoints.map f) (hf f)).f q).hom.app U
      ((e Y q).hom.hom.app U x)
  rw [holomorphicExteriorToPushforward_apply,
    ModuleForget.holomorphicModuleSheafForgetIso_apply, ModuleForget.holomorphicModuleSheafForgetIso_apply]
  exact (holomorphicSheafDirectPullback_app (schemeComplexPoints.map f) (hf f) U.unop q x).symm

#print axioms ordinaryAnalyticFormUnit_forget
#print axioms holomorphicExteriorToPushforward_forget

end
end MumfordUpstream.NativeHolomorphicExteriorPullback
