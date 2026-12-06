import MumfordUpstream.OpenHolomorphicInjectiveReadout
import MumfordUpstream.AdditiveOpenSectionQuasiIso
import MumfordUpstream.AbsoluteSingularCoefficientReadout

/-! The local holomorphic Betti map is the map read in the same
injective cochain resolution used for ordinary localization. -/

namespace MumfordUpstream.OpenHolomorphicIntegrationSheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.AdditiveSmoothSingularResolution MumfordUpstream.AdditiveOpenSectionQuasiIso
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.HolomorphicBettiIntegration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev c := ModuleCat.of ℂ ℂ
private abbrev F : C ⥤ B := forget₂ _ _
private abbrev G := F.mapHomologicalComplex (.up ℕ)
private abbrev S (X : TopCat.{0}) (U : Opens X) :=
  (supportEvaluation X U).mapHomologicalComplex (.up ℕ)
private abbrev Hf {K : CochainComplex C ℕ} (n : ℕ) := (K.sc n).mapHomologyIso F

variable (E : Type) (X : TopCat.{0}) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (U : Opens X)

private abbrev h := holomorphicOpenSectionToSheaf E X U
private abbrev r := OpenSheafComparison.singularCochainsToOpenSheafSections c X U
private abbrev s := ManifoldSmooth.manifoldSmoothCochainRestriction E c U
private abbrev t := Holomorphic.PresheafInclusion.openInclusionCochainMap E X U ≫
    ManifoldOpenIntegration.manifoldOpenIntegration E U
private abbrev g := holomorphicToAdditiveInjective E X
private abbrev f := singularToAdditiveInjectiveFromSmooth E X

/-- The comparison at an arbitrary open agrees with ordinary Betti
integration on the actual holomorphic cohomology classes. -/
theorem holomorphicOpenSection_additiveBetti (n : ℕ) :
    homologyMap (G.map (h E X U) ≫ (S X U).map (g E X)) n =
      (Hf (K := Holomorphic.DeRhamComplex.complex E U) n).hom ≫
        F.map (holomorphicCohomologyToBetti E U n) ≫
        (Hf (K := Basic.singularCochains c (TopCat.of U)) n).inv ≫
        homologyMap (G.map (r X U) ≫ (S X U).map (f E X)) n := by
  let p := SectionSheafification.Integration.sectionSheafification
    (ManifoldSmoothPresheaf.manifoldSmoothPresheafComplex E X c) U
  let D := (ManifoldSmoothSections.manifoldSmoothPresheafSectionsIso E X c U).inv ≫ p
  let k := G.map D ≫ (S X U).map (smoothToAdditiveInjective E X)
  have ha : G.map (h E X U) ≫ (S X U).map (g E X) = G.map (t E X U) ≫ k := by
    rw [holomorphicSection_additiveInjective_readout]
    change G.map (_ ≫ _ ≫ D) ≫ _ = _
    rw [← Category.assoc, G.map_comp, Category.assoc]
  have hb : G.map (r X U) ≫ (S X U).map (f E X) = G.map (s E X U) ≫ k := by
    rw [singularSection_additiveInjective_readout]
    change G.map (s E X U ≫ D) ≫ (S X U).map (smoothToAdditiveInjective E X) = _
    rw [G.map_comp,Category.assoc]
  have ht : homologyMap (t E X U) n =
      holomorphicCohomologyToBetti E U n ≫ homologyMap (s E X U) n := by
    let z := GlobalSmoothComparison.manifoldSmoothCohomologyIso E U n
    have hz := GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom E U n
    change homologyMap (t E X U) n =
      homologyMap (Holomorphic.DeRhamComplex.inclusionCochainMap E U ≫
        SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap E U) n ≫
        z.inv ≫ homologyMap (s E X U) n
    change z.hom = homologyMap (s E X U) n at hz
    rw [← hz,z.inv_hom_id,Category.comp_id]
    apply congrArg (fun a => homologyMap a n)
    change (_ ≫ (IntrinsicOpenDeRham.intrinsicOpenDeRhamIso E U).inv) ≫
      ((IntrinsicOpenDeRham.intrinsicOpenDeRhamIso E U).hom ≫ _) = _
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
  have hn (L M : CochainComplex C ℕ) (a : L ⟶ M) :
      homologyMap (G.map a) n ≫ (Hf (K := M) n).hom =
        (Hf (K := L) n).hom ≫ F.map (homologyMap a n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map a) F
  rw [ha,hb,homologyMap_comp,homologyMap_comp]
  let e := Hf (K := ManifoldSmooth.manifoldSmoothCochains E c U) n
  let d := Hf (K := Basic.singularCochains c (TopCat.of U)) n
  have h₃ : homologyMap (G.map (t E X U)) n =
      (Hf (K := Holomorphic.DeRhamComplex.complex E U) n).hom ≫
        F.map (holomorphicCohomologyToBetti E U n) ≫
        (Hf (K := Basic.singularCochains c (TopCat.of U)) n).inv ≫
        homologyMap (G.map (s E X U)) n := by
    apply (cancel_mono e.hom).mp
    rw [hn,ht,F.map_comp]
    have he : d.inv ≫ homologyMap (G.map (s E X U)) n ≫ e.hom = F.map (homologyMap (s E X U) n) :=
      (congrArg (d.inv ≫ ·) (hn _ _ (s E X U))).trans (d.inv_hom_id_assoc _)
    simp only [Category.assoc]
    exact congrArg (fun m => (Hf n).hom ≫ F.map (holomorphicCohomologyToBetti E U n) ≫ m) he.symm
  simpa only [Category.assoc,homologyMap_comp,k] using congrArg (· ≫ homologyMap k n) h₃

#print axioms holomorphicOpenSection_additiveBetti

variable [MetrizableSpace X] [StronglyLocallyContractibleSpace X]

omit [MetrizableSpace X] in
private theorem singularToAdditiveInjectiveFromSmooth_quasiIso : QuasiIso (f E X) := by
  let a := complexSingularAugmentationNat X
  let b := SheafResolution.singularSheafResolutionMap X
  let : QuasiIso b := SheafResolution.quasiIso_singularSheafResolutionMap X
  let J := sheafForget X
  let p := (CochainComplex.single₀ (X.Sheaf B)).map (complexSingularConstantIso X).hom
  let q := (singleMapHomologicalComplex J (.up ℕ) 0).inv.app
    (LocallyConstantSheaf.locallyConstantSheaf X)
  let r := (J.mapHomologicalComplex (.up ℕ)).map b
  let : QuasiIso r := inferInstanceAs (QuasiIso ((J.mapHomologicalComplex (.up ℕ)).map b))
  let : QuasiIso a := inferInstanceAs (QuasiIso ((p ≫ q) ≫ r))
  let : QuasiIso (a ≫ f E X) :=
    (singularToAdditiveInjectiveFromSmooth_augmentation E X).symm ▸
      (OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℂ)).quasiIso
  exact quasiIso_of_comp_left a (f E X)

/-- Taking sections of the injective model computes the
ordinary continuous Betti cohomology on the given open. -/
theorem singularOpenSection_additiveInjective_isIso (n : ℕ) :
    IsIso (homologyMap (G.map (r X U) ≫ (S X U).map (f E X)) n) := by
  let : QuasiIso (f E X) := singularToAdditiveInjectiveFromSmooth_quasiIso E X
  let I := OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℂ)
  let : QuasiIso ((S X U).map (f E X)) := additiveNatSections_quasiIso U (f E X)
    (fun n => by
      letI : TopCat.Sheaf.IsFlasque ((SheafResolution.singularSheafComplex X).X n) :=
        SheafFlasque.sheafifiedSingularCochains_isFlasque_of_metrizable c X n
      exact sheafForgetFlasque ((SheafResolution.singularSheafComplex X).X n))
    (fun n => @InjectiveFlasque.TopCat.injective_isFlasque X _ (I.injective n))
  let : MetricSpace X := metrizableSpaceMetric X
  let : QuasiIso (r X U) :=
    OpenSheafComparison.quasiIso_singularCochainsToOpenSheafSections_of_paracompact ℂ X U
  let : QuasiIso (G.map (r X U)) := inferInstance
  infer_instance

#print axioms singularOpenSection_additiveInjective_isIso

end
end MumfordUpstream.OpenHolomorphicIntegrationSheaf
