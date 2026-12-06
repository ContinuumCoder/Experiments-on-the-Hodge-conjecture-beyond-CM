import MumfordUpstream.AdditiveSmoothSingularResolution
import MumfordUpstream.OpenHolomorphicIntegrationSheaf
import OAI.AlgebraicGeometry.Comparison.Betti.SectionSheafification

/-! The holomorphic and ordinary Betti readouts on any open are
computed in the same additive resolution of constants. -/

namespace MumfordUpstream.OpenHolomorphicIntegrationSheaf

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.AdditiveSmoothSingularResolution
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.DeRham.Comparison.CechComplexAugmentation
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldOpenIntegration
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev c := ModuleCat.of ℂ ℂ
private abbrev F : C ⥤ Ab := forget₂ _ _
private abbrev G := F.mapHomologicalComplex (.up ℕ)
private abbrev E₀ (X : TopCat.{0}) (U : Opens X) :=
  (supportEvaluation X U).mapHomologicalComplex (.up ℕ)
private abbrev ev {X : TopCat.{0}} (U : Opens X) := FlasqueBiproduct.sections U
private abbrev u {X : TopCat.{0}} (K : CochainComplex (X.Presheaf C) ℕ) (U : Opens X) :=
  SectionSheafification.Integration.sectionSheafification K U

variable (E : Type) (X : TopCat.{0}) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (U : Opens X)

private abbrev hol := Holomorphic.Presheaf.presheafComplex E X
private abbrev sm := ManifoldSmoothPresheaf.manifoldSmoothPresheafComplex E X c
private abbrev j := Holomorphic.PresheafInclusion.openInclusionCochainMap E X U

private def holomorphicSectionsIso :
    presheafComplexSections U (hol E X) ≅ Holomorphic.DeRhamComplex.complex E U :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro a b hab
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

def holomorphicOpenSectionToSheaf := (holomorphicSectionsIso E X U).inv ≫ u (hol E X) U

theorem holomorphicOpenSectionToSheaf_value (q : ℕ) (a : Holomorphic.DeRhamComplex.forms E U q) :
    (holomorphicOpenSectionToSheaf E X U).f q a =
      (Holomorphic.SheafSections.holomorphicSheafSectionIso E X U q).hom a := by
  unfold holomorphicOpenSectionToSheaf
  simp only [comp_f,holomorphicSectionsIso,HomologicalComplex.Hom.isoOfComponents_inv_f,
    Iso.refl_inv, Category.id_comp]
  rfl

private abbrev hu := holomorphicOpenSectionToSheaf
private abbrev su := (ManifoldSmoothSections.manifoldSmoothPresheafSectionsIso E X c U).inv ≫ u (sm E X) U

private theorem holomorphic_section_integration :
    hu E X U ≫ (((ev U).mapHomologicalComplex (.up ℕ)).map
      (Holomorphic.SheafComplex.inclusionSheafMap E X ≫ IntegrationSheafMap.integrationSheafMap E X)) =
    j E X U ≫ manifoldOpenIntegration E U ≫ su E X U := by
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [hu, su, holomorphicSectionsIso, comp_f,
    HomologicalComplex.Hom.isoOfComponents_inv_f, Iso.refl_inv,
    ManifoldSmoothSections.manifoldSmoothPresheafSectionsIso_inv_f, Category.id_comp]
  exact openHolomorphicIntegrationSheaf_component E X n U

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
private theorem continuous_section_restriction :
    OpenSheafComparison.singularCochainsToOpenSheafSections c X U ≫
      (((ev U).mapHomologicalComplex (.up ℕ)).map (SmoothSheafResolution.manifoldSmoothSheafRestriction E X c)) =
    ManifoldSmooth.manifoldSmoothCochainRestriction E c U ≫ su E X U := by
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [su,comp_f,OpenSheafComparison.singularCochainsToOpenSheafSections_f,
    ManifoldSmoothSections.manifoldSmoothPresheafSectionsIso_inv_f,Category.id_comp]
  exact openSingularSmoothSheaf_component E X n U

private abbrev readSmooth := (E₀ X U).map (smoothToAdditiveInjective E X)

/-- The local holomorphic cochain reaches the injective model through
the actual integration on that open. -/
theorem holomorphicSection_additiveInjective_readout :
    G.map (hu E X U) ≫ (E₀ X U).map (holomorphicToAdditiveInjective E X) =
      G.map (j E X U ≫ manifoldOpenIntegration E U ≫ su E X U) ≫ readSmooth E X U := by
  let e := E₀ X U
  let k := smoothToAdditiveInjective E X
  let a := Holomorphic.SheafComplex.inclusionSheafMap E X ≫ IntegrationSheafMap.integrationSheafMap E X
  let g := (sheafForget X).mapHomologicalComplex (.up ℕ)
  let v := ((ev U).mapHomologicalComplex (.up ℕ)).map a
  change G.map (hu E X U) ≫ e.map (g.map a ≫ k) = _
  rw [e.map_comp,← Category.assoc]
  have h : e.map (g.map a) = G.map v := rfl
  rw [h,← G.map_comp, holomorphic_section_integration]

/-- The same local additive comparison of an ordinary singular cochain
is its restriction to smooth simplices followed by sheafification. -/
theorem singularSection_additiveInjective_readout :
    G.map (OpenSheafComparison.singularCochainsToOpenSheafSections c X U) ≫
      (E₀ X U).map (singularToAdditiveInjectiveFromSmooth E X) =
    G.map (ManifoldSmooth.manifoldSmoothCochainRestriction E c U ≫ su E X U) ≫ readSmooth E X U := by
  let e := E₀ X U
  let k := smoothToAdditiveInjective E X
  let a := SmoothSheafResolution.manifoldSmoothSheafRestriction E X c
  let g := (sheafForget X).mapHomologicalComplex (.up ℕ)
  let v := ((ev U).mapHomologicalComplex (.up ℕ)).map a
  change G.map (OpenSheafComparison.singularCochainsToOpenSheafSections c X U) ≫ e.map (g.map a ≫ k) = _
  rw [e.map_comp,← Category.assoc]
  have h : e.map (g.map a) = G.map v := rfl
  rw [h,← G.map_comp, continuous_section_restriction]

#print axioms holomorphicSection_additiveInjective_readout
#print axioms singularSection_additiveInjective_readout

end
end MumfordUpstream.OpenHolomorphicIntegrationSheaf
