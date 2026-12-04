import MumfordUpstream.CubicNativeFilteredPoleReduction
import MumfordUpstream.CubicPoleCochainRepresentative
import MumfordUpstream.DerivedSingleRepresentative
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
import OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain

/-! # Ordinary relative Betti equivariance through integration on the complement -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev U := ambientComplement
private abbrev T := ↥U
private abbrev W := ↥((⊤ : Opens CompactAmbient) ⊓ U)
private abbrev d : ambientTop ⟶ ambientTop := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev hd : MapsTo d (U : Set ambientTop) U := fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property
private abbrev dT : TopCat.of T ⟶ TopCat.of T := (TopCat.isoOfHomeo ambientComplementSignHomeomorphism).hom
private abbrev hT := ambientComplementSignHomeomorphism_contMDiff
private abbrev K := Holomorphic.DeRhamComplex.complex AmbientModel T
private abbrev I := smoothSimplexIntegrationCochainMap AmbientModel T
private abbrev J := Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel T
private abbrev B := GlobalSmoothComparison.manifoldSmoothCohomologyIso AmbientModel T 5
private abbrev CSh := TopCat.Sheaf (ModuleCat.{0} ℂ) ((Opens.toTopCat ambientTop).obj U)
private abbrev Γ := complementGlobalSections
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev S := FlasqueBiproduct.sections (X := TopCat.of T) (⊤ : Opens T)

local instance poleIntegrationComplementDerived : HasDerivedCategory.{1} CSh := HasDerivedCategory.standard _
local instance poleIntegrationModuleDerived : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
local instance poleIntegrationΓRightAdjoint : Γ.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) (ModuleCat.{0} ℂ)).isRightAdjoint
local instance poleIntegrationΓAdditive : Γ.Additive := Functor.additive_of_preserves_binary_products _
local instance poleIntegrationSAdditive : S.Additive :=
  FlasqueBiproduct.sectionsAdditive (X := TopCat.of T) (⊤ : Opens (TopCat.of T))
local instance poleIntegrationStrongLocal : StronglyLocallyContractibleSpace T :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace AmbientModel CompactAmbient U
local instance poleIntegrationMetrizable : MetrizableSpace T := by
  let : MetrizableSpace CompactAmbient := MumfordUpstream.CubicAmbientSeparation.compactAmbient_metrizableSpace
  change MetrizableSpace (↥ambientComplement)
  infer_instance

private abbrev H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) 5

private abbrev pT := Holomorphic.HolomorphicPullback.pullbackCochainMap ambientComplementSignHomeomorphism hT
private abbrev sT := ManifoldSmoothFunctor.manifoldSmoothPullback AmbientModel AmbientModel C
  ambientComplementSignHomeomorphism (OAI.Analysis.DifferentialForms.Manifold.Holomorphic.contMDiff_real_of_complex hT)
private abbrev dTcoh := Functor.singularCohomologyPullback C dT 5

/-- Integration of holomorphic cocycles followed by genuine ordinary-to-smooth
singular comparison in the same complex manifold. -/
def complementGlobalHolomorphicCohomologyToBetti : K.homology 5 ⟶ Basic.singularCohomology C (TopCat.of T) 5 :=
  homologyMap (J ≫ I) 5 ≫ B.inv

private theorem complementSingularRestriction_deck : dTcoh ≫ B.hom = B.hom ≫ homologyMap sT 5 := by
  change homologyMap (Functor.singularPullback C dT) 5 ≫ B.hom = B.hom ≫ homologyMap sT 5
  rw [GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom, ← homologyMap_comp, ← homologyMap_comp]
  congr 1
  exact ManifoldSmoothFunctor.manifoldSmoothCochainRestriction_naturality C ambientComplementSignHomeomorphism
    (OAI.Analysis.DifferentialForms.Manifold.Holomorphic.contMDiff_real_of_complex hT)

private theorem complementGlobalHolomorphicCohomologyToBetti_deck :
    homologyMap pT 5 ≫ complementGlobalHolomorphicCohomologyToBetti = complementGlobalHolomorphicCohomologyToBetti ≫ dTcoh := by
  apply (cancel_mono B.hom).mp
  have h : pT ≫ (J ≫ I) = (J ≫ I) ≫ sT := by
    rw [← Category.assoc, Holomorphic.HolomorphicPullback.pullbackCochainMap_inclusion, Category.assoc,
      smoothSimplexIntegrationCochainMap_naturality, ← Category.assoc]
  simp only [complementGlobalHolomorphicCohomologyToBetti, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [complementSingularRestriction_deck, Iso.inv_hom_id_assoc, ← homologyMap_comp, ← homologyMap_comp, h]

private def globalPoleComplementForm (a : WitnessGlobalDoublePoleForms) : K.X 5 :=
  Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic 5 a.val

private theorem globalPoleComplementForm_deck (a : WitnessGlobalDoublePoleForms) :
    globalPoleComplementForm (globalPoleSign 5 2 singularSupport singularSupport_sign a) =
      pT.f 5 (globalPoleComplementForm a) := by
  have eq_pullback (f g : T → W) (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
      (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g) (h : f = g) :
      Holomorphic.HolomorphicPullback.pullback f hf 5 a.val = Holomorphic.HolomorphicPullback.pullback g hg 5 a.val := by
    subst g
    rfl
  change Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic 5
      (globalComplementSign 5 a.val) = Holomorphic.HolomorphicPullback.pullback ambientComplementSignHomeomorphism hT 5
        (Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic 5 a.val)
  unfold globalComplementSign
  rw [← Holomorphic.HolomorphicPullback.pullback_comp, ← Holomorphic.HolomorphicPullback.pullback_comp]
  apply eq_pullback
  rfl

private def globalPoleCocycle (a : WitnessGlobalDoublePoleForms) : Representatives.cochainCocycles K 5 :=
  ⟨globalPoleComplementForm a, (Representatives.mem_cochainCocycles_iff K 5 _).mpr (by
    rw [Holomorphic.DeRhamComplex.complex_d]
    apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
    change Module.finrank ℂ AmbientModel < 6
    simp [AmbientModel])⟩

/-- The relative class obtained by ordinary singular integration of the
actual global holomorphic double-pole form. -/
def witnessIntegratedDoublePoleClass (a : WitnessGlobalDoublePoleForms) : WitnessRelativeBetti6 :=
  relativeCohomologyConnecting C ambientTop (U : Set ambientTop) 5
    (complementGlobalHolomorphicCohomologyToBetti (Representatives.cochainClass K 5 (globalPoleCocycle a)))

theorem witnessIntegratedDoublePoleClass_deck (a : WitnessGlobalDoublePoleForms) :
    witnessIntegratedDoublePoleClass (globalPoleSign 5 2 singularSupport singularSupport_sign a) =
      relativeSingularCohomologyMap C d hd 6 (witnessIntegratedDoublePoleClass a) := by
  have h : globalPoleCocycle (globalPoleSign 5 2 singularSupport singularSupport_sign a) =
      RepresentativesNaturality.cochainCocycleMap pT 5 (globalPoleCocycle a) :=
    Subtype.ext (globalPoleComplementForm_deck a)
  unfold witnessIntegratedDoublePoleClass
  rw [h, ← RepresentativesNaturality.cochainClass_naturality]
  let u := Representatives.cochainClass K 5 (globalPoleCocycle a)
  have e := ConcreteCategory.congr_hom complementGlobalHolomorphicCohomologyToBetti_deck u
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  rw [e]
  exact (ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C d hd 5)
    (complementGlobalHolomorphicCohomologyToBetti u)).symm

/-- The normalized hypercohomology class of a double pole is precisely the
relative boundary of its ordinary singular integral over the complement. -/
theorem witnessGlobalDoublePoleClass_eq_integration (a : WitnessGlobalDoublePoleForms) :
    witnessGlobalDoublePoleClass a = witnessIntegratedDoublePoleClass a := by
  let P : CochainComplex CSh ℕ := Holomorphic.SheafComplex.sheafComplex AmbientModel T
  let Q := DerivedCategory.Plus.Q (C := ModuleCat.{0} ℂ)
  let L := Γ.mapCochainComplexPlus.obj complementHolomorphicComplexPlus
  let M := (S.mapHomologicalComplex (.up ℕ)).obj P
  let A := ambientGlobalSections.obj ambientDoublePoleFiveForms
  let g := ambientDoublePoleComplementCochain
  let e := ΓCochainTopIso P
  let α := ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℂ) 5).app A).inv
  let u := Γ.rightDerivedFunctorPlusUnit.app complementHolomorphicComplexPlus
  let z := globalPoleCocycle a
  let f : K ⟶ M := complementHolomorphicSheafSections
  let a' : A := (globalPoleSectionsIso 5 2 singularSupport).inv a
  have hz : (((singleObjXSelf (.up ℤ) 5 A).inv ≫ g.hom.f 5 ≫ e.hom.f 5) ≫
      (M.extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by simp [E])).hom) a' =
      (RepresentativesNaturality.cochainCocycleMap f 5 z).val := by
    let x := (singleObjXSelf (.up ℤ) 5 A).inv ≫ g.hom.f 5
    let w := (complementExtendXAt 5).hom
    let b := (globalSectionsTopIso (TopCat.of T)).hom.app (P.X 5)
    have he : e.hom.f 5 ≫ (M.extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by simp [E])).hom = Γ.map w ≫ b :=
      ΓCochainTopIso_hom_f P 5
    change ((x ≫ e.hom.f 5) ≫ (M.extendXIso E (show E.f (5 : ℕ) = (5 : ℤ) by simp [E])).hom) a' =
      f.f 5 (globalPoleComplementForm a)
    rw [Category.assoc]
    exact (ConcreteCategory.congr_hom (congrArg (x ≫ ·) he) a').trans (by
      change _ = complementHolomorphicSheafSections.f 5 (globalPoleComplementForm a)
      rw [complementHolomorphicSheafSections_f_apply]
      have hₐ := ambientDoublePoleComplementCochain_top_apply a
      change (((singleObjXSelf (.up ℤ) 5 A).inv ≫ g.hom.f 5 ≫ Γ.map w ≫ b)) a' = _ at hₐ
      have hₐ' : (x ≫ Γ.map w ≫ b) a' =
          ((toSheafify (Opens.grothendieckTopology T) ((Holomorphic.Presheaf.presheafComplex AmbientModel T).X 5)).app
            (Opposite.op (⊤ : Opens T)))
            (Holomorphic.HolomorphicPullback.pullback (Subtype.val : (⊤ : Opens T) → T)
              contMDiff_subtype_val 5 (globalPoleComplementForm a)) := by
        simpa only [x, Category.assoc, globalPoleComplementForm] using hₐ
      exact hₐ'.trans rfl)
  have hr := Mumford.DerivedSingleRepresentative.singleDerivedCochainClass 5 A L M g e a'
    (RepresentativesNaturality.cochainCocycleMap f 5 z) hz
  have hr' : (α ≫ H.map (Q.map g) ≫ (ΓCochainTopCohomologyIso P 5).hom) a' =
      homologyMap f 5 (Representatives.cochainClass K 5 z) := by
    exact hr.trans (RepresentativesNaturality.cochainClass_naturality f 5 z).symm
  let δ := relativeCohomologyConnecting C ambientTop (U : Set ambientTop) 5
  let r := (ΓCochainTopCohomologyIso P 5).hom
  let i := homologyMap ((S.mapHomologicalComplex (.up ℕ)).map
    (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T ≫
      IntegrationSheafMap.integrationSheafMap AmbientModel T ≫
        Smooth.SingularInjective.Integration.smoothSingularToInjective AmbientModel T)) 5
  let j := (SingularInjective.singularInjectiveSectionsCohomologyIso (TopCat.of T) 5).inv
  let β := (complementHolomorphicBettiIso 5).hom
  let c := Representatives.cochainClass K 5 z
  have h : H.map u ≫ β = r ≫ i ≫ j := complementHolomorphicBettiIso_unit_injective 5
  have hmap : ambientGlobalDoublePoleToRelativeBetti = (α ≫ H.map (Q.map g) ≫ r) ≫ (i ≫ j) ≫ δ := by
    rw [ambientGlobalDoublePoleToRelativeBetti_cochain_factorization]
    change α ≫ H.map (Q.map g ≫ u) ≫ β ≫ δ = _
    rw [H.map_comp]
    simp only [Category.assoc, reassoc_of% h]
  have hint := ConcreteCategory.congr_hom (complementHolomorphicSheafSections_integration 5) c
  change (homologyMap f 5 ≫ i ≫ j) c = complementGlobalHolomorphicCohomologyToBetti c at hint
  change ambientGlobalDoublePoleToRelativeBetti a' = δ (complementGlobalHolomorphicCohomologyToBetti c)
  have h' := ConcreteCategory.congr_hom hmap a'
  change ambientGlobalDoublePoleToRelativeBetti a' = δ ((i ≫ j) ((α ≫ H.map (Q.map g) ≫ r) a')) at h'
  exact h'.trans ((congrArg (fun p => δ ((i ≫ j) p)) hr').trans (congrArg δ hint))

theorem witnessGlobalDoublePoleClass_deck (a : WitnessGlobalDoublePoleForms) :
    witnessGlobalDoublePoleClass (globalPoleSign 5 2 singularSupport singularSupport_sign a) =
      relativeSingularCohomologyMap C d hd 6 (witnessGlobalDoublePoleClass a) := by
  rw [witnessGlobalDoublePoleClass_eq_integration, witnessGlobalDoublePoleClass_eq_integration]
  exact witnessIntegratedDoublePoleClass_deck a

#print axioms witnessIntegratedDoublePoleClass_deck
#print axioms witnessGlobalDoublePoleClass_eq_integration
#print axioms witnessGlobalDoublePoleClass_deck

end

end MumfordUpstream.CubicAmbientTopology
