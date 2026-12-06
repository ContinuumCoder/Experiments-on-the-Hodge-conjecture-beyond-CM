import MumfordUpstream.AnalyticCartierDerivedInjectiveModel
import MumfordUpstream.AdditiveCocycleClass
import MumfordUpstream.SectionCohomologyNatStalk
import MumfordUpstream.AnalyticCartierCochainSections

/-! A closed logarithmic section whose ordinary period persists locally
detects the map to the derived direct image of constants. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.AdditiveCocycleClass MumfordUpstream.AdditiveSmoothSingularResolution
open MumfordUpstream.HolomorphicBettiIntegration MumfordUpstream.OpenHolomorphicIntegrationSheaf
open MumfordUpstream.SectionCohomologyStalkNonvanishing MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev A := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev c := ModuleCat.of ℂ ℂ
private abbrev F : C ⥤ A := forget₂ _ _
private abbrev G := F.mapHomologicalComplex (.up ℕ)
private abbrev T (Z : Over complexBase) := schemeComplexPointsFunctor.obj Z
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z
private abbrev S (X : TopCat.{0}) (U : Opens X) := (supportEvaluation X U).mapHomologicalComplex (.up ℕ)
private abbrev P (X : TopCat.{0}) := X.Sheaf A

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) [IsOpenImmersion j.left]
  [MetrizableSpace (T U)] [StronglyLocallyContractibleSpace (T U)]

local instance localLogCharted (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :
    ChartedSpace (E Z) (T Z) := inferInstanceAs (ChartedSpace (E Z) (schemeComplexPoints Z))
local instance localLogManifold (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :
    IsManifold 𝓘(ℂ,E Z) ∞ (T Z) := inferInstanceAs (IsManifold 𝓘(ℂ,E Z) ∞ (schemeComplexPoints Z))

private abbrev inc {D : Scheme.{0}} (i : D ⟶ Y.left)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
    (hdis : ∀ x : D, i x ∉ j.left.opensRange) :=
  analyticCartierLogOrdinaryTermMap j i hI hdis

private abbrev openForms (V : Opens (T Y)) := DeRhamComplex.complex (E U) (preimageOpen j V)
private abbrev pre (V : Opens (T Y)) : Opens (T U) := preimageOpen j V
private abbrev O := analyticOpenHolomorphicCochains j
private abbrev t := holomorphicToAdditiveInjective (E U) (T U)
private abbrev read (V : Opens (T Y)) (n : ℕ) :=
  SheafSections.holomorphicSheafSectionIso (E U) (T U) (pre j V) n

private theorem localIntegration_nonzero (V : Opens (T Y))
    (z : Representatives.cochainCocycles (openForms j V) 1)
    (hz : holomorphicCohomologyToBetti (E U) (pre j V) 1
      (Representatives.cochainClass _ 1 z) ≠ 0) :
    homologyMap (G.map (holomorphicOpenSectionToSheaf (E U) (T U) (pre j V)) ≫
      (S (T U) (pre j V)).map (t (U := U))) 1
        ((((openForms j V).sc 1).mapHomologyIso F).inv (Representatives.cochainClass _ 1 z)) ≠ 0 := by
  let a := G.map (holomorphicOpenSectionToSheaf (E U) (T U) (pre j V))
  let h := (S (T U) (pre j V)).map (t (U := U))
  have hn := ConcreteCategory.congr_hom (holomorphicOpenSection_additiveBetti (E U) (T U) (pre j V) 1)
    ((((openForms j V).sc 1).mapHomologyIso F).inv (Representatives.cochainClass _ 1 z))
  let q := Representatives.cochainClass (openForms j V) 1 z
  let e := ((openForms j V).sc 1).mapHomologyIso F
  let d := ((Basic.singularCochains c (TopCat.of (pre j V))).sc 1).mapHomologyIso F
  let r₀ := G.map (OpenSheafComparison.singularCochainsToOpenSheafSections c (T U) (pre j V)) ≫
    (S (T U) (pre j V)).map (singularToAdditiveInjectiveFromSmooth (E U) (T U))
  let v := holomorphicCohomologyToBetti (E U) (pre j V) 1
  let : IsIso (homologyMap r₀ 1) := singularOpenSection_additiveInjective_isIso (E U) (T U) (pre j V) 1
  have hc : e.hom (e.inv q) = q := ConcreteCategory.congr_hom e.inv_hom_id q
  change homologyMap (a ≫ h) 1 (e.inv q) = homologyMap r₀ 1 (d.inv (v (e.hom (e.inv q)))) at hn
  rw [hn,hc]
  intro hzero
  apply hz
  exact (ConcreteCategory.bijective_of_isIso d.inv).1
    ((ConcreteCategory.bijective_of_isIso (homologyMap r₀ 1)).1
      (hzero.trans (by rw [map_zero,map_zero])))

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hdis : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev stalk (x : T Y) := TopCat.Sheaf.forget A (T Y) ⋙ TopCat.Presheaf.stalkFunctor A x
private abbrev L := analyticCartierLogAdditiveTerm i hI
private abbrev m := inc j i hI hdis

variable [∀ n, Mono (m j i hI hdis n)]
  (hd : ∀ (n : ℕ) (x : T Y) (a : (stalk x).obj (L i hI n)),
    ∃ b : (stalk x).obj (L i hI (n+1)),
      (stalk x).map (m j i hI hdis (n+1)) b =
        (stalk x).map (m j i hI hdis n ≫ (O j).d n (n+1)) a)

private abbrev log := analyticCartierLogCochain j i hI hdis hd
private abbrev μ := analyticLogToComplementInjectiveCochain j i hI hdis hd

/-- The local criterion uses the actual logarithmic inclusion,
with degree one ordinary classes computed by integration. -/
theorem analyticCartierInjectiveLocalClass_nonzero (x : T Y)
    (B : Opens (T Y)) (hx : x ∈ B)
    (a : ((log j i hI hdis hd).X 1).presheaf.obj (op B))
    (ha : ((log j i hI hdis hd).d 1 2).hom.app (op B) a = 0)
    (hb : ∀ (V : Opens (T Y)) (_ : x ∈ V) (s : V ⟶ B),
      ∃ (W : Opens (T Y)) (v : W ⟶ V) (z : Representatives.cochainCocycles (openForms j W) 1),
        (m j i hI hdis 1).hom.app (op W) (((log j i hI hdis hd).X 1).presheaf.map (v ≫ s).op a) =
          (read j W 1).hom z.val ∧
        holomorphicCohomologyToBetti (E U) (pre j W) 1 (Representatives.cochainClass _ 1 z) ≠ 0) :
    homologyMap (μ j i hI hdis hd) 1 ≠ 0 := by
  let K := log j i hI hdis hd
  let f := μ j i hI hdis hd
  let i₀ := analyticCartierLogCochainInclusion j i hI hdis hd
  let K₀ := (S (T Y) B).obj K
  let a₀ := additiveCohomologyClass K₀ 1 a ha
  let M := ((TopCat.Sheaf.pushforward A (schemeComplexPointsFunctor.map j)).mapHomologicalComplex (.up ℕ)).obj
    (OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (T U) (AddCommGrpCat.of ℂ)).cocomplex
  have detect (V : Opens (T Y)) (s : V ⟶ B)
      (z : Representatives.cochainCocycles (openForms j V) 1)
      (hz : (m j i hI hdis 1).hom.app (op V) (K.X 1 |>.presheaf.map s.op a) =
        (read j V 1).hom z.val)
      (hz₀ : holomorphicCohomologyToBetti (E U) (pre j V) 1 (Representatives.cochainClass _ 1 z) ≠ 0) :
      homologyMap (restrictSectionComplex M s) 1 (homologyMap ((S (T Y) B).map f) 1 a₀) ≠ 0 := by
    let C₀ := (S (T Y) V).obj K
    let s₀ := restrictSectionComplex K s
    let s₁ := restrictSectionComplex M s
    have h : (S (T Y) B).map f ≫ s₁ = s₀ ≫ (S (T Y) V).map f := by
      apply HomologicalComplex.Hom.ext
      funext n
      exact ((f.f n).hom.naturality s.op).symm
    change homologyMap s₁ 1 (homologyMap ((S (T Y) B).map f) 1 a₀) ≠ 0
    rw [← ConcreteCategory.comp_apply, ← homologyMap_comp,h,homologyMap_comp,ConcreteCategory.comp_apply]
    change homologyMap ((S (T Y) V).map f) 1
      (homologyMap s₀ 1 (additiveCohomologyClass K₀ 1 a ha)) ≠ 0
    rw [additiveCohomologyClass_natural 1 s₀ a ha]
    let a' := s₀.f 1 a
    have ha' : C₀.d 1 2 a' = 0 := by
      have ha₀ : K₀.d 1 2 a = 0 := ha
      rw [← ConcreteCategory.comp_apply,s₀.comm,ConcreteCategory.comp_apply,ha₀,map_zero]
    rw [additiveCohomologyClass_natural 1 ((S (T Y) V).map f) a' ha']
    have ht : ((S (T Y) V).map i₀).f 1 a' =
        (G.map (holomorphicOpenSectionToSheaf (E U) (T U) (pre j V))).f 1 z.val :=
      hz.trans (holomorphicOpenSectionToSheaf_value (E U) (T U) (pre j V) 1 z.val).symm
    let k := G.map (holomorphicOpenSectionToSheaf (E U) (T U) (pre j V)) ≫
      (S (T U) (pre j V)).map (t (U := U))
    have hclosed : (G.obj (openForms j V)).d 1 2 z.val = 0 :=
      (Representatives.mem_cochainCocycles_iff (openForms j V) 1 z.val).mp z.property
    have hcomp := additiveCohomologyClass_natural 1 k z.val hclosed
    rw [additiveCohomologyClass_forget] at hcomp
    have hx : ((S (T Y) V).map f).f 1 a' = k.f 1 z.val :=
      congrArg (((S (T U) (pre j V)).map (t (U := U))).f 1) ht
    have hEq : ∀ {J : CochainComplex A ℕ} {u v : J.X 1} (h : u = v)
        (hu : J.d 1 2 u = 0) (hv : J.d 1 2 v = 0),
        additiveCohomologyClass J 1 u hu = additiveCohomologyClass J 1 v hv := by
      intro J u v h hu hv
      subst v
      rfl
    exact fun hzero => localIntegration_nonzero j V z hz₀
      (hcomp.trans ((hEq hx _ _).symm.trans hzero))
  apply natHomologyMap_ne_zero_of_local_class f 1 x B hx a₀
  intro V hxV s hzero
  obtain ⟨W,v,z,hz,hz₀⟩ := hb V hxV s
  apply detect W (v ≫ s) z hz hz₀
  have hcomp : restrictSectionComplex M (v ≫ s) =
      restrictSectionComplex M s ≫ restrictSectionComplex M v := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact (M.X n).presheaf.map_comp s.op v.op
  rw [hcomp, homologyMap_comp, ConcreteCategory.comp_apply, hzero, map_zero]

#print axioms analyticCartierInjectiveLocalClass_nonzero

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
