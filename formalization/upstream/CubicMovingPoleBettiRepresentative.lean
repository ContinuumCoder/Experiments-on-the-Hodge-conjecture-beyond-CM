import MumfordUpstream.CubicMovingSimplePoleCohomology
import MumfordUpstream.CubicMovingAmbientClassNormalization
import MumfordUpstream.DerivedSingleRepresentative

/-! The degree-five ordinary Betti image of a moving double pole is
the singular integral of its actual complement form. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set HomologicalComplex
open CategoryTheory.Functor
open Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology Mumford.DerivedSingleUnit
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open MumfordUpstream.FilteredHolomorphicBettiRealization
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev D := ModuleCat.{0} ℂ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := ambientTop
private abbrev U (q : CubicPlaneParameter) := movingCubicComplement q
private abbrev T (q : CubicPlaneParameter) := (Opens.toTopCat ambientTop).obj (U q)
private abbrev W (q : CubicPlaneParameter) := ↥((⊤ : Opens X) ⊓ U q)
private abbrev Sh (Z : TopCat.{0}) := TopCat.Sheaf D Z
private abbrev F := ambientGlobalSections
private abbrev G (q : CubicPlaneParameter) := Sheaf.Γ (Opens.grothendieckTopology (T q)) D
private abbrev J (q : CubicPlaneParameter) := TopCat.Sheaf.pushforward D (U q).inclusion'
private abbrev Φ := presheafToSheaf (Opens.grothendieckTopology X) D
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev B (q : CubicPlaneParameter) := Φ.obj (polePresheaf (A q) 5 2 (movingMarks q))
private abbrev S (q : CubicPlaneParameter) := FlasqueBiproduct.sections (X := T q) (⊤ : Opens (T q))
private abbrev ΓTop (Z : TopCat.{0}) := globalSectionsTopIso Z

local instance (Z : TopCat.{0}) : HasDerivedCategory.{1} (Sh Z) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} D := HasDerivedCategory.standard _
local instance : F.IsRightAdjoint := (constantSheafΓAdj (Opens.grothendieckTopology X) D).isRightAdjoint
local instance : F.Additive := Functor.additive_of_preserves_binary_products _
local instance (Z : TopCat.{0}) : (Sheaf.Γ (Opens.grothendieckTopology Z) D).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology Z) D).isRightAdjoint
local instance (Z : TopCat.{0}) : (Sheaf.Γ (Opens.grothendieckTopology Z) D).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (q : CubicPlaneParameter) : (G q).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology (T q)) D).isRightAdjoint
local instance (q : CubicPlaneParameter) : (G q).Additive := Functor.additive_of_preserves_binary_products _
local instance (q : CubicPlaneParameter) : (J q).Additive where map_add := by intros; rfl
local instance (q : CubicPlaneParameter) : ChartedSpace AmbientModel (T q) :=
  inferInstanceAs (ChartedSpace AmbientModel (↥(U q)))
local instance (q : CubicPlaneParameter) : IsManifold 𝓘(ℂ, AmbientModel) ∞ (T q) :=
  inferInstanceAs (IsManifold 𝓘(ℂ, AmbientModel) ∞ (↥(U q)))
local instance (q : CubicPlaneParameter) : MetrizableSpace (T q) := by
  let : MetrizableSpace CompactAmbient := MumfordUpstream.CubicAmbientSeparation.compactAmbient_metrizableSpace
  change MetrizableSpace (↥(U q))
  infer_instance
local instance (q : CubicPlaneParameter) : StronglyLocallyContractibleSpace (T q) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace AmbientModel X (U q)

private abbrev L (q : CubicPlaneParameter) := openHolomorphicDeRham X (U q) AmbientModel
private abbrev H := DerivedCategory.Plus.homologyFunctor D 5
private abbrev P (q : CubicPlaneParameter) := Holomorphic.SheafComplex.sheafComplex AmbientModel (T q)
private abbrev sectionsIso (q : CubicPlaneParameter) : J q ⋙ F ≅ G q := complementSectionsIso X (U q)

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = movingMarks q)

private abbrev poles := movingPointIdealPoleTerms q hJ
private abbrev cmp := canonicalPointIdealOrdinaryComparison X (U q) ambientForms_six_isZero
private abbrev pres := (poles q hJ).filteredPresentation (cmp q)
private abbrev last := lastTermInclusion (Φ.map (poles q hJ).d) 5
private abbrev j := (pres q hJ).inclusion

private def comparisonCochain :
    single (F.obj (B q)) 5 ⟶ (G q).mapCochainComplexPlus.obj (L q) :=
  ((mapSingleIso F (B q) 5).inv ≫ F.mapCochainComplexPlus.map (last q hJ)) ≫
    F.mapCochainComplexPlus.map (j q hJ) ≫
    canonicalComplementCochainSections X (U q) (L q)

private theorem movingPoleBetti_cochain_factorization :
    (movingPoleHypercohomologyIso q hJ).hom ≫ movingPointIdealFilteredBettiMap q hJ =
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso D 5).app (F.obj (B q))).inv ≫
      H.map ((DerivedCategory.Plus.Q (C := D)).map (comparisonCochain q hJ) ≫
        (G q).rightDerivedFunctorPlusUnit.app (L q)) ≫ (holomorphicBettiIso (T q) AmbientModel 5).hom := by
  let Q := DerivedCategory.Plus.Q (C := D)
  let U₀ := F.rightDerivedFunctorPlusUnit.app (poles q hJ).complex
  let k := DerivedCategory.Plus.Q.map (j q hJ)
  let v := (J q).rightDerivedFunctorPlusUnit.app (L q)
  let u := (G q).rightDerivedFunctorPlusUnit.app (L q)
  let e := ((canonicalComplementDerivedSections X (U q)).app (DerivedCategory.Plus.Q.obj (L q))).hom
  let β := (mapSingleIso F (B q) 5).inv ≫ F.mapCochainComplexPlus.map (last q hJ)
  let γ := canonicalComplementCochainSections X (U q) (L q)
  let α := ((DerivedCategory.singleFunctorCompHomologyFunctorIso D 5).app (F.obj (B q))).inv
  let b := (holomorphicBettiIso (T q) AmbientModel 5).hom
  have h₀ := (lastTermGlobalSectionsMap_unit_factorization F (Φ.map (poles q hJ).d) 5).trans
    (singleLowestSectionsIso_comp_map F (B q) 5 (last q hJ))
  let h := F.mapCochainComplexPlus.map (j q hJ)
  let U₁ := F.rightDerivedFunctorPlusUnit.app ((J q).mapCochainComplexPlus.obj (L q))
  let V := F.rightDerivedFunctorPlus.map v
  let M := F.rightDerivedFunctorPlus.map (k ≫ v) ≫ e
  have h₁ : U₀ ≫ F.rightDerivedFunctorPlus.map k = Q.map h ≫ U₁ :=
    (F.rightDerivedFunctorPlusUnit.naturality (j q hJ)).symm
  have h₂ : U₁ ≫ V ≫ e = Q.map γ ≫ u := canonicalComplementDerivedSections_unit X (U q) (L q)
  have hComp : U₀ ≫ M = Q.map (h ≫ γ) ≫ u := by
    change U₀ ≫ (F.rightDerivedFunctorPlus.map (k ≫ v) ≫ e) = _
    rw [F.rightDerivedFunctorPlus.map_comp]
    calc
      _ = (U₀ ≫ F.rightDerivedFunctorPlus.map k) ≫ V ≫ e := by simp only [V,Category.assoc]
      _ = Q.map h ≫ U₁ ≫ V ≫ e := by rw [h₁,Category.assoc]
      _ = _ := by rw [h₂,Q.map_comp,Category.assoc]
  have hMap : H.map U₀ ≫ H.map M = H.map (Q.map (h ≫ γ) ≫ u) :=
    (H.map_comp U₀ M).symm.trans (congrArg H.map hComp)
  change _ = α ≫ H.map (Q.map (β ≫ h ≫ γ) ≫ u) ≫ b
  rw [movingPoleHypercohomologyIso_hom,h₀]
  change (α ≫ H.map (Q.map β) ≫ H.map U₀) ≫ (H.map M ≫ b) = _
  calc
    _ = α ≫ H.map (Q.map β) ≫ (H.map U₀ ≫ H.map M) ≫ b := by simp only [Category.assoc]
    _ = α ≫ (H.map (Q.map β) ≫ H.map (Q.map (h ≫ γ) ≫ u)) ≫ b := by rw [hMap]; simp only [Category.assoc]
    _ = _ := by
      rw [← H.map_comp]
      have hq : Q.map β ≫ Q.map (h ≫ γ) ≫ u = Q.map (β ≫ h ≫ γ) ≫ u := by
        rw [← Category.assoc,← Q.map_comp β (h ≫ γ)]
      change (α ≫ H.map (Q.map β ≫ Q.map (h ≫ γ) ≫ u)) ≫ b =
        α ≫ H.map (Q.map (β ≫ h ≫ γ) ≫ u) ≫ b
      rw [hq,Category.assoc]

private def toComplement : T q → W q := fun x => ⟨x.val,trivial,x.property⟩

private theorem toComplement_holomorphic : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (toComplement q) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_subtype_val

private abbrev poleSections := poleSubmodule (A q) 5 2 (movingMarks q) ⊤

/-- Literal pullback of a moving ambient double pole to the complement. -/
def movingPoleComplementForm (a : poleSections q) : (Holomorphic.DeRhamComplex.complex AmbientModel (T q)).X 5 :=
  Holomorphic.HolomorphicPullback.pullback (toComplement q) (toComplement_holomorphic q) 5 a.val

private theorem cochain_top_apply (a : poleSections q) :
    ((singleObjXSelf (.up ℤ) 5 (F.obj (B q))).inv ≫ (comparisonCochain q hJ).hom.f 5 ≫
      (G q).map (MumfordUpstream.ProjectiveHypersurfaceFilteredPoles.complementExtendXAt X (U q) 5).hom ≫
      (ΓTop (T q)).hom.app ((P q).X 5)) ((movingPoleGlobalSectionsIso q 5 2 (movingMarks q)).inv a) =
    (holomorphicSheafSections (T q) AmbientModel).f 5 (movingPoleComplementForm q a) := by
  let f := (j q hJ).hom.f 5
  let g := (last q hJ).hom.f 5
  let t := (canonicalAmbientDirectImage X (U q)).hom.f 5
  let w := (MumfordUpstream.ProjectiveHypersurfaceFilteredPoles.complementExtendXAt X (U q) 5).hom
  let Wtop := (⊤ : Opens X)
  let V := (⊤ : Opens (T q))
  let b := (ΓTop X).hom.app (B q)
  let b' := (ΓTop X).hom.app ((L q).obj.X 5 |> (J q).obj)
  let e := singleObjXSelf (.up ℤ) 5 (F.obj (B q))
  let e' := singleObjXSelf (.up ℤ) 5 (B q)
  let n := canonicalComplementCochainSections X (U q) (L q)
  let p := (poles q hJ).inclFive
  let v := (ambientExtendXAt X (U q) 5).inv
  have hn : n.hom.f 5 ≫ (G q).map w ≫ (ΓTop (T q)).hom.app ((P q).X 5) =
      b' ≫ ((J q).map w).hom.app (op Wtop) := by
    rw [show n.hom.f 5 = (sectionsIso q).hom.app ((L q).obj.X 5) from
      canonicalComplementCochainSections_f X (U q) (L q) 5]
    have h₁ : (G q).map w ≫ (ΓTop (T q)).hom.app ((P q).X 5) =
        (ΓTop (T q)).hom.app ((L q).obj.X 5) ≫ ((J q).map w).hom.app (op Wtop) :=
      (ΓTop (T q)).hom.naturality w
    rw [h₁,← Category.assoc]
    let E := (ΓTop (T q)).app ((L q).obj.X 5)
    have h₂ : (sectionsIso q).hom.app ((L q).obj.X 5) ≫
        (ΓTop (T q)).hom.app ((L q).obj.X 5) = b' := by
      change (b' ≫ (𝟙 _ ≫ E.inv)) ≫ E.hom = b'
      rw [Category.id_comp,Category.assoc,E.inv_hom_id]
      exact Category.comp_id b'
    exact congrArg (fun z => z ≫ ((J q).map w).hom.app (op Wtop)) h₂
  have hm : (mapSingleIso F (B q) 5).inv.hom.f 5 = e.hom ≫ F.map e'.inv :=
    singleMapHomologicalComplex_inv_app_self F (.up ℤ) 5 (B q)
  have hg : e'.inv ≫ g ≫ f = Φ.map p ≫ v ≫ t := by
    have r := PointIdealPoleTerms.lastTermInclusion_filteredPresentation_f (poles q hJ) (cmp q)
    change g ≫ f = e'.hom ≫ Φ.map p ≫ v ≫ t at r
    rw [r,Iso.inv_hom_id_assoc]
  have hα : e.inv ≫ (comparisonCochain q hJ).hom.f 5 ≫ (G q).map w ≫ (ΓTop (T q)).hom.app ((P q).X 5) =
      b ≫ (Φ.map p ≫ v ≫ t ≫ (J q).map w).hom.app (op Wtop) := by
    change e.inv ≫ (((mapSingleIso F (B q) 5).inv.hom.f 5 ≫ F.map g) ≫ F.map f ≫ n.hom.f 5) ≫ _ = _
    simp only [Category.assoc,hm,Iso.inv_hom_id_assoc,hn]
    rw [← Category.assoc (F.map g),← Category.assoc (F.map e'.inv),← F.map_comp,← F.map_comp]
    let γ : B q ⟶ (J q).obj ((L q).obj.X 5) := e'.inv ≫ g ≫ f
    have hnat : F.map γ ≫ b' = b ≫ γ.hom.app (op Wtop) := (ΓTop X).hom.naturality γ
    change (F.map γ ≫ b') ≫ ((J q).map w).hom.app (op Wtop) = _
    exact (congrArg (fun z => z ≫ ((J q).map w).hom.app (op Wtop)) hnat).trans <|
      (Category.assoc _ _ _).trans (congrArg (fun k => b ≫ (k ≫ (J q).map w).hom.app (op Wtop)) hg)
  rw [hα,holomorphicSheafSections_f_apply]
  let a' := (movingPoleGlobalSectionsIso q 5 2 (movingMarks q)).inv a
  let e'' := (ΓTop X).app (B q)
  let i'' := (toSheafify (Opens.grothendieckTopology X) (polePresheaf (A q) 5 2 (movingMarks q))).app (op Wtop)
  have ha : b a' = i'' a := by
    change e''.hom ((i'' ≫ e''.inv) a) = i'' a
    rw [ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom e''.inv_hom_id (i'' a)
  change ((Φ.map p ≫ v ≫ t ≫ (J q).map w).hom.app (op Wtop)) (b a') = _
  rw [ha]
  let ca : (poles q hJ).five.obj (op Wtop) := a
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun f => f.app (op Wtop)) (toSheafify_naturality (Opens.grothendieckTopology X) p).symm) ca
  change (i'' ≫ (Φ.map p).hom.app (op Wtop)) a =
    ((p.app (op Wtop)) ≫ (toSheafify (Opens.grothendieckTopology X) ((complementPresheafComplex X (U q)).X 5)).app (op Wtop)) a at hp
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at hp
  change ((v ≫ t ≫ (J q).map w).hom.app (op Wtop)) ((Φ.map p).hom.app (op Wtop) (i'' a)) = _
  refine (congrArg ((v ≫ t ≫ (J q).map w).hom.app (op Wtop)) hp).trans ?_
  exact (canonicalAmbientDirectImage_apply X (U q) 5 Wtop a.val).trans (by
    change _ = ((toSheafify (Opens.grothendieckTopology (T q)) ((Holomorphic.Presheaf.presheafComplex AmbientModel (T q)).X 5)).app (op V))
      (Holomorphic.HolomorphicPullback.pullback (Subtype.val : V → T q) contMDiff_subtype_val 5 (movingPoleComplementForm q a))
    unfold movingPoleComplementForm
    rw [← Holomorphic.HolomorphicPullback.pullback_comp]
    rfl)

private def poleCocycle (a : poleSections q) : Representatives.cochainCocycles
    (Holomorphic.DeRhamComplex.complex AmbientModel (T q)) 5 :=
  ⟨movingPoleComplementForm q a,(Representatives.mem_cochainCocycles_iff _ 5 _).mpr (by
    rw [Holomorphic.DeRhamComplex.complex_d]
    apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
    change Module.finrank ℂ AmbientModel < 6
    simp [AmbientModel])⟩

/-- Ordinary Betti class obtained by singular integration of the
literal moving global double pole. -/
def movingIntegratedDoublePoleClass (a : poleSections q) : Basic.singularCohomology C (T q) 5 :=
  holomorphicChartCohomologyToBetti (T q) 5 (Representatives.cochainClass _ 5 (poleCocycle q a))

theorem movingIntegratedDoublePoleClass_eq_topIntegral (a : poleSections q) :
    movingIntegratedDoublePoleClass q a = movingComplementTopIntegral q a.val :=
  (movingComplementTopIntegral_eq_pullback q a.val (poleCocycle q a) rfl).symm

/-- Comparison with the actual native filtered complex retains the
integration representative and its normalization. -/
theorem movingPoleBetti_eq_integration (a : poleSections q) :
    movingPointIdealFilteredBettiMap q hJ ((movingPoleHypercohomologyIso q hJ).hom
      ((movingPoleGlobalSectionsIso q 5 2 (movingMarks q)).inv a)) = movingIntegratedDoublePoleClass q a := by
  let Q := DerivedCategory.Plus.Q (C := D)
  let M := ((S q).mapHomologicalComplex (.up ℕ)).obj (P q)
  let A := F.obj (B q)
  let g := comparisonCochain q hJ
  let e := MumfordUpstream.CanonicalHolomorphicBettiRealization.ΓCochainTopIso (T q) (P q)
  let α := ((DerivedCategory.singleFunctorCompHomologyFunctorIso D 5).app A).inv
  let u := (G q).rightDerivedFunctorPlusUnit.app (L q)
  let z := poleCocycle q a
  let f := holomorphicSheafSections (T q) AmbientModel
  let a' := (movingPoleGlobalSectionsIso q 5 2 (movingMarks q)).inv a
  have hz : (((singleObjXSelf (.up ℤ) 5 A).inv ≫ g.hom.f 5 ≫ e.hom.f 5) ≫
      (M.extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by simp [E])).hom) a' =
      (RepresentativesNaturality.cochainCocycleMap f 5 z).val := by
    let x := (singleObjXSelf (.up ℤ) 5 A).inv ≫ g.hom.f 5
    let w := (MumfordUpstream.ProjectiveHypersurfaceFilteredPoles.complementExtendXAt X (U q) 5).hom
    let b := (ΓTop (T q)).hom.app ((P q).X 5)
    have he : e.hom.f 5 ≫ (M.extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by simp [E])).hom = (G q).map w ≫ b :=
      MumfordUpstream.CanonicalHolomorphicBettiRealization.ΓCochainTopIso_hom_f (T q) (P q) 5
    change ((x ≫ e.hom.f 5) ≫ (M.extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by simp [E])).hom) a' =
      f.f 5 (movingPoleComplementForm q a)
    rw [Category.assoc,he]
    rw [Category.assoc]
    exact cochain_top_apply q hJ a
  have hr := Mumford.DerivedSingleRepresentative.singleDerivedCochainClass 5 A ((G q).mapCochainComplexPlus.obj (L q)) M g e a'
    (RepresentativesNaturality.cochainCocycleMap f 5 z) hz
  let r := (MumfordUpstream.CanonicalHolomorphicBettiRealization.ΓCochainTopCohomologyIso (T q) (P q) 5).hom
  have hr' : (α ≫ H.map (Q.map g) ≫ r) a' = homologyMap f 5 (Representatives.cochainClass _ 5 z) :=
    hr.trans (RepresentativesNaturality.cochainClass_naturality f 5 z).symm
  let i := homologyMap (((S q).mapHomologicalComplex (.up ℕ)).map
    (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel (T q) ≫
      IntegrationSheafMap.integrationSheafMap AmbientModel (T q) ≫
        Smooth.SingularInjective.Integration.smoothSingularToInjective AmbientModel (T q))) 5
  let v := (SingularInjective.singularInjectiveSectionsCohomologyIso (T q) 5).inv
  let β := (holomorphicBettiIso (T q) AmbientModel 5).hom
  let c := Representatives.cochainClass _ 5 z
  have h : H.map u ≫ β = r ≫ i ≫ v := holomorphicBettiIso_unit (T q) AmbientModel 5
  have hmap : (movingPoleHypercohomologyIso q hJ).hom ≫ movingPointIdealFilteredBettiMap q hJ =
      (α ≫ H.map (Q.map g) ≫ r) ≫ i ≫ v := by
    rw [movingPoleBetti_cochain_factorization]
    change α ≫ H.map (Q.map g ≫ u) ≫ β = _
    rw [H.map_comp]
    change α ≫ H.map (Q.map g) ≫ (H.map u ≫ β) = _
    rw [h]
    simp only [Category.assoc]
  have hint := ConcreteCategory.congr_hom (holomorphicSheafSections_integration (T q) AmbientModel 5) c
  change (homologyMap f 5 ≫ i ≫ v) c = holomorphicChartCohomologyToBetti (T q) 5 c at hint
  have h' := ConcreteCategory.congr_hom hmap a'
  change _ = (i ≫ v) ((α ≫ H.map (Q.map g) ≫ r) a') at h'
  exact h'.trans ((congrArg (fun p => (i ≫ v) p) hr').trans hint)

#print axioms movingPoleBetti_eq_integration

end
end MumfordUpstream.CubicAmbientTopology
