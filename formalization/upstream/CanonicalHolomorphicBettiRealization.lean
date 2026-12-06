import MumfordUpstream.FilteredHolomorphicBettiRealization
import MumfordUpstream.CubicComplementBetti
import MumfordUpstream.SingularResolutionGlobalSections
import MumfordUpstream.HolomorphicConstantCochain
import OAI.AlgebraicGeometry.Comparison.Betti.AugmentationCoefficientNormalization

/-! The ordinary comparison for the native holomorphic complex on a
complex manifold, with the same injective singular model as the
fixed witness. -/

namespace MumfordUpstream.CanonicalHolomorphicBettiRealization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.SingularResolutionGlobalSections
open Mumford.DeligneIntersectionComplex
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.{0} ℂ
private abbrev Sh (T : TopCat.{0}) := TopCat.Sheaf C T
private abbrev E := ComplexShape.embeddingUpIntGE 0
private def Γ (T : TopCat.{0}) : Sh T ⥤ C := Sheaf.Γ (Opens.grothendieckTopology T) C

local instance ordinarySheafDerived (T : TopCat.{0}) : HasDerivedCategory.{1} (Sh T) :=
  HasDerivedCategory.standard _
local instance ordinaryModuleDerived : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance ordinaryΓAdjoint (T : TopCat.{0}) : (Γ T).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) C).isRightAdjoint
local instance ordinaryΓAdditive (T : TopCat.{0}) : (Γ T).Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem extensionStrictlyGE {T : TopCat.{0}} (K : CochainComplex (Sh T) ℕ) :
    CochainComplex.IsStrictlyGE (K.extend E) 0 := by
  apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
  intro n hn
  apply HomologicalComplex.isZero_extend_X
  intro i hi
  have h : (i : ℤ) = n := by simpa [E, ComplexShape.embeddingUpIntGE] using hi
  omega

private def natComplexPlus {T : TopCat.{0}} (K : CochainComplex (Sh T) ℕ) :
    CochainComplex.Plus (Sh T) := ⟨K.extend E, 0, extensionStrictlyGE K⟩

private def natComplexMap {T : TopCat.{0}} {K L : CochainComplex (Sh T) ℕ} (f : K ⟶ L) :
    natComplexPlus K ⟶ natComplexPlus L :=
  (CochainComplex.Plus.fullyFaithfulι (Sh T)).preimage (HomologicalComplex.extendMap f E)

private def derivedIsoOfNatQuasiIso {T : TopCat.{0}} {K L : CochainComplex (Sh T) ℕ}
    (f : K ⟶ L) (hf : QuasiIso f) :
    DerivedCategory.Plus.Q.obj (natComplexPlus K) ≅ DerivedCategory.Plus.Q.obj (natComplexPlus L) := by
  let g := natComplexMap f
  have hg : QuasiIso g.hom := (HomologicalComplex.quasiIso_extendMap_iff f E).mpr hf
  letI := Localization.inverts (DerivedCategory.Plus.Q (C := Sh T)) (CochainComplex.Plus.quasiIso (Sh T)) g hg
  exact asIso (DerivedCategory.Plus.Q.map g)

private abbrev constantNat (T : TopCat.{0}) : CochainComplex (Sh T) ℕ :=
  (CochainComplex.single₀ (Sh T)).obj
    (OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf T)

variable (T : TopCat.{0}) [MetrizableSpace T] [StronglyLocallyContractibleSpace T]
private abbrev resolution := SingularInjective.singularInjectiveResolution T
private abbrev I := natComplexPlus (resolution T).cocomplex
private abbrev S := FlasqueBiproduct.sections (⊤ : Opens T)

private def ΓTopIso : Γ T ≅ S T := Sheaf.ΓNatIsoSheafSections _ _ (isTerminalTop : IsTerminal (⊤ : Opens T))

def ΓCochainTopIso (K : CochainComplex (Sh T) ℕ) :
    (((Γ T).mapHomologicalComplex (.up ℤ)).obj (K.extend E)) ≅
      (((S T).mapHomologicalComplex (.up ℕ)).obj K).extend E :=
  (NatIso.mapHomologicalComplex (ΓTopIso T) (.up ℤ)).app (K.extend E) ≪≫ Complex.Extension.mapExtendIso (S T) E K

def ΓCochainTopCohomologyIso (K : CochainComplex (Sh T) ℕ) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj ((DerivedCategory.Plus.Q (C := C)).obj
      ((Γ T).mapCochainComplexPlus.obj (natComplexPlus K))) ≅
    (((S T).mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  (DerivedCategory.homologyFunctorFactors C (n : ℤ)).app _ ≪≫
    (HomologicalComplex.homologyFunctor C (.up ℤ) (n : ℤ)).mapIso (ΓCochainTopIso T K) ≪≫
    (((S T).mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso E (by simp [E, ComplexShape.embeddingUpIntGE])

private theorem ΓCochainTopCohomologyIso_naturality {K L : CochainComplex (Sh T) ℕ} (f : K ⟶ L) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map ((DerivedCategory.Plus.Q (C := C)).map
      ((Γ T).mapCochainComplexPlus.map (natComplexMap f))) ≫ ((ΓCochainTopCohomologyIso T) L n).hom =
    ((ΓCochainTopCohomologyIso T) K n).hom ≫ homologyMap (((S T).mapHomologicalComplex (.up ℕ)).map f) n := by
  let H := HomologicalComplex.homologyFunctor C (.up ℤ) (n : ℤ)
  let Q := DerivedCategory.Plus.Q (C := C)
  let H' := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let g := ((Γ T).mapCochainComplexPlus.map (natComplexMap f)).hom
  let e := DerivedCategory.homologyFunctorFactors C (n : ℤ)
  let a (P : CochainComplex (Sh T) ℕ) := e.hom.app ((Γ T).mapCochainComplexPlus.obj (natComplexPlus P)).obj
  let b (P : CochainComplex (Sh T) ℕ) := (NatIso.mapHomologicalComplex (ΓTopIso T) (.up ℤ)).hom.app (P.extend E)
  let c (P : CochainComplex (Sh T) ℕ) := (Complex.Extension.mapExtendIso (S T) E P).hom
  let d (P : CochainComplex (Sh T) ℕ) := ((((S T).mapHomologicalComplex (.up ℕ)).obj P).extendHomologyIso E
    (show E.f n = (n : ℤ) by simp [E, ComplexShape.embeddingUpIntGE])).hom
  let f₀ := H'.map (Q.map ((Γ T).mapCochainComplexPlus.map (natComplexMap f)))
  let f₁ := ((S T).mapHomologicalComplex (.up ℤ)).map (extendMap f E)
  let f₂ := extendMap (((S T).mapHomologicalComplex (.up ℕ)).map f) E
  let f₃ := homologyMap (((S T).mapHomologicalComplex (.up ℕ)).map f) n
  have h₀ : f₀ ≫ a L = a K ≫ H.map g := e.hom.naturality g
  have h₁ : g ≫ b L = b K ≫ f₁ := (NatIso.mapHomologicalComplex (ΓTopIso T) (.up ℤ)).hom.naturality (extendMap f E)
  have h₂ : f₁ ≫ c L = c K ≫ f₂ := Complex.Extension.mapExtendIso_naturality (S T) E f
  have h₃ : H.map f₂ ≫ d L = d K ≫ f₃ := extendHomologyIso_hom_naturality (((S T).mapHomologicalComplex (.up ℕ)).map f) E
    (show E.f n = (n : ℤ) by simp [E, ComplexShape.embeddingUpIntGE])
  change f₀ ≫ (a L ≫ H.map (b L ≫ c L) ≫ d L) = (a K ≫ H.map (b K ≫ c K) ≫ d K) ≫ f₃
  rw [H.map_comp, H.map_comp]
  have h₁' : H.map g ≫ H.map (b L) = H.map (b K) ≫ H.map f₁ := by rw [← H.map_comp, h₁, H.map_comp]
  have h₂' : H.map f₁ ≫ H.map (c L) = H.map (c K) ≫ H.map f₂ := by rw [← H.map_comp, h₂, H.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₀, reassoc_of% h₁', reassoc_of% h₂', h₃]

theorem ΓCochainTopIso_hom_f (K : CochainComplex (Sh T) ℕ) (n : ℕ) :
    ((ΓCochainTopIso T) K).hom.f (n : ℤ) ≫
      ((((S T).mapHomologicalComplex (.up ℕ)).obj K).extendXIso E
        (show E.f n = (n : ℤ) by simp [E])).hom =
    (Γ T).map (K.extendXIso E (show E.f n = (n : ℤ) by simp [E])).hom ≫ (ΓTopIso T).hom.app (K.X n) := by
  let u := (K.extendXIso E (show E.f n = (n : ℤ) by simp [E])).hom
  change ((ΓTopIso T).hom.app ((K.extend E).X (n : ℤ)) ≫ (Complex.Extension.mapExtendIso (S T) E K).hom.f (n : ℤ)) ≫ _ = _
  rw [Category.assoc, ResolutionMapExtension.Complex.mapExtendIso_hom_f]
  exact ((ΓTopIso T).hom.naturality u).symm

private theorem termInjective (i : ℤ) : Injective ((I T).obj.X i) := by
  by_cases hi : 0 ≤ i
  · let j := i.toNat
    have h : E.f j = i := by simp [E, ComplexShape.embeddingUpIntGE, j, Int.toNat_of_nonneg hi]
    exact Injective.of_iso ((resolution T).cocomplex.extendXIso E h).symm
      (inferInstance : Injective ((resolution T).cocomplex.X j))
  · have hZ : IsZero ((I T).obj.X i) := by
      apply HomologicalComplex.isZero_extend_X
      intro j hj
      have h : (j : ℤ) = i := by simpa [E, ComplexShape.embeddingUpIntGE] using hj
      omega
    exact hZ.injective

private def constantCohomologyToBetti (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj
      ((Γ T).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (natComplexPlus (constantNat T)))) ≅
    Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n := by
  let H := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let enc := derivedIsoOfNatQuasiIso (resolution T).ι (resolution T).quasiIso
  let u := (Γ T).rightDerivedFunctorPlusUnit.app (I T)
  let L : CochainComplex (InjectiveObject (Sh T)) ℤ :=
    HomologicalComplex.liftObjectProperty _ (I T).obj (termInjective T)
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι (Sh T))]
    exact extensionStrictlyGE (resolution T).cocomplex
  let J : CochainComplex.Plus (InjectiveObject (Sh T)) := ⟨L, 0, hL⟩
  have hu : IsIso u := by
    change IsIso ((Γ T).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι (Sh T)).mapCochainComplexPlus.obj J))
    infer_instance
  exact H.mapIso ((Γ T).rightDerivedFunctorPlus.mapIso enc ≪≫ (@asIso _ _ _ _ u hu).symm) ≪≫
    ΓCochainTopCohomologyIso T (resolution T).cocomplex n ≪≫
    (SingularInjective.singularInjectiveSectionsCohomologyIso T n).symm

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private def holomorphicToConstantIso :
    DerivedCategory.Plus.Q.obj (natComplexPlus (Holomorphic.SheafComplex.sheafComplex F T)) ≅
      DerivedCategory.Plus.Q.obj (natComplexPlus (constantNat T)) :=
  derivedIsoOfNatQuasiIso (Holomorphic.SheafComplex.inclusionSheafMap F T)
    (Holomorphic.SheafQuasiIso.inclusionSheafMap_quasiIso F T) ≪≫
  (derivedIsoOfNatQuasiIso (DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation F T)
    (DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation_quasiIso F T)).symm

/-- The canonical ordinary comparison. It uses the augmentation by
locally constant functions and the injective singular resolution. -/
def holomorphicBettiIso (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj
      ((Γ T).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (natComplexPlus (Holomorphic.SheafComplex.sheafComplex F T)))) ≅
    Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n :=
  (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).mapIso
    ((Γ T).rightDerivedFunctorPlus.mapIso (holomorphicToConstantIso T F)) ≪≫
    constantCohomologyToBetti T n


private theorem natComplexMap_comp {K L P : CochainComplex (Sh T) ℕ} (f : K ⟶ L) (g : L ⟶ P) :
    natComplexMap (f ≫ g) = natComplexMap f ≫ natComplexMap g :=
  (CochainComplex.Plus.fullyFaithfulι (Sh T)).map_injective (HomologicalComplex.extendMap_comp f g E)

private abbrev K : CochainComplex (Sh T) ℕ := Holomorphic.SheafComplex.sheafComplex F T
private abbrev smoothAug := DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation F T
private abbrev integrationResolutionMap := IntegrationSheafMap.integrationSheafMap F T ≫
  Smooth.SingularInjective.Integration.smoothSingularToInjective F T

private abbrev std := DeRhamResolution.constantComplexSheafOn T
private abbrev loc := OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf T
private abbrev coeff := DeRhamResolution.constantComplexLocallyConstantIsoOn T
private abbrev smoothComplex := SheafDeRham.manifoldDeRhamSheafComplex F T
private abbrev stdAug := DeRhamResolution.manifoldDeRhamSheafAugmentation F T

private def standardToLocallyConstantPlus : singleZero (std T) ⟶ natComplexPlus (constantNat T) :=
  ⟨(CochainComplex.singleFunctor (Sh T) 0).map (coeff T).hom ≫
    (extendSingleIso E (loc T) 0 0 rfl).inv⟩

private def standardSmoothAugmentationPlus : singleZero (std T) ⟶ natComplexPlus (smoothComplex T F) :=
  ⟨AugmentationExtension.Complex.extendAugmentation (stdAug T F)⟩

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 10000 in
private theorem standardSmoothAugmentationPlus_normalization :
    standardSmoothAugmentationPlus T F = standardToLocallyConstantPlus T ≫ natComplexMap (smoothAug T F) := by
  apply (CochainComplex.Plus.fullyFaithfulι (Sh T)).map_injective
  let v : std T ⟶ loc T := (coeff T).hom
  let f : loc T ⟶ (smoothComplex T F).X 0 := LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf F T
  have hf : f ≫ (smoothComplex T F).d 0 1 = 0 :=
    DeRhamResolution.manifoldLocallyConstantToDeRham_comp_d F T
  have h : stdAug T F = (CochainComplex.single₀ (Sh T)).map v ≫ smoothAug T F :=
    @AugmentationCoefficientNormalization.ComplexExtension.fromSingleAugmentation_precomp
      (Sh T) _ _ (std T) (loc T) (smoothComplex T F) v f hf
  change AugmentationExtension.Complex.extendAugmentation (stdAug T F) = _
  rw [h,AugmentationCoefficientNormalization.ComplexExtension.extendAugmentation_precomp]
  let g := (CochainComplex.singleFunctor (Sh T) 0).map v
  let i := (extendSingleIso E (loc T) 0 0 rfl).inv
  let d := extendMap (smoothAug T F) E
  change g ≫ (i ≫ d) = (g ≫ i) ≫ d
  exact (Category.assoc g i d).symm

private theorem standardSmoothAugmentationPlus_quasiIso : QuasiIso (standardSmoothAugmentationPlus T F).hom := by
  have h := (quasiIso_extendMap_iff (stdAug T F) E).mpr
    (DeRhamResolution.manifoldDeRhamSheafAugmentation_quasiIso F T)
  change QuasiIso ((extendSingleIso E (std T) 0 0 rfl).inv ≫ extendMap (stdAug T F) E)
  infer_instance

private def standardSmoothAugmentationIso :=
  @asIso _ _ _ _ (DerivedCategory.Plus.Q.map (standardSmoothAugmentationPlus T F))
    (Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso (Sh T))
      (standardSmoothAugmentationPlus T F) (standardSmoothAugmentationPlus_quasiIso T F))

/-- The ordinary Betti comparison through the standard constant-sheaf
augmentation of the smooth de Rham complex. -/
def standardSmoothBettiIso (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj
      ((Γ T).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (natComplexPlus (smoothComplex T F)))) ≅
    Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n :=
  (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).mapIso
    ((Γ T).rightDerivedFunctorPlus.mapIso (standardSmoothAugmentationIso T F).symm) ≪≫
    singularGlobalComparison (T := T) n

/-- The two realizations of the holomorphic class agree through the
actual inclusion into the smooth de Rham complex. -/
theorem holomorphicBettiIso_eq_standardSmooth (n : ℕ) :
    (holomorphicBettiIso T F n).hom =
      (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map ((Γ T).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (natComplexMap (Holomorphic.SheafComplex.inclusionSheafMap F T)))) ≫
      (standardSmoothBettiIso T F n).hom := by
  let Q := DerivedCategory.Plus.Q (C := Sh T)
  let H := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let R := (Γ T).rightDerivedFunctorPlus
  let RΓ := R ⋙ H
  let a := standardSmoothAugmentationIso T F
  let b := derivedIsoOfNatQuasiIso (smoothAug T F)
    (DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation_quasiIso F T)
  let r := derivedIsoOfNatQuasiIso (resolution T).ι (resolution T).quasiIso
  let c := Q.map (standardConstantToSingularResolution T)
  let t := Q.map (standardToLocallyConstantPlus T)
  let j := Q.map (natComplexMap (Holomorphic.SheafComplex.inclusionSheafMap F T))
  have ha : a.hom = t ≫ b.hom := by
    change Q.map (standardSmoothAugmentationPlus T F) = _
    rw [standardSmoothAugmentationPlus_normalization,Q.map_comp]
    rfl
  have hc : c = t ≫ r.hom := by
    have hMap : standardConstantToSingularResolution T =
        standardToLocallyConstantPlus T ≫ natComplexMap (resolution T).ι := by
      apply (CochainComplex.Plus.fullyFaithfulι (Sh T)).map_injective
      let g := (CochainComplex.singleFunctor (Sh T) 0).map (coeff T).hom
      let i := (extendSingleIso E (loc T) 0 0 rfl).inv
      let d := extendMap (resolution T).ι E
      change g ≫ (i ≫ d) = (g ≫ i) ≫ d
      exact (Category.assoc g i d).symm
    change Q.map (standardConstantToSingularResolution T) =
      Q.map (standardToLocallyConstantPlus T) ≫ Q.map (natComplexMap (resolution T).ι)
    exact (congrArg Q.map hMap).trans (Q.map_comp _ _)
  have hAug : a.inv ≫ c = b.inv ≫ r.hom := by
    apply (Iso.cancel_iso_hom_left a _ _).mp
    rw [Iso.hom_inv_id_assoc,hc,ha,Category.assoc,Iso.hom_inv_id_assoc]
  let : ∀ i, Injective ((I T).obj.X i) := termInjective T
  let u := @asIso _ _ _ _ ((Γ T).rightDerivedFunctorPlusUnit.app (I T))
    (isIso_rightDerivedUnit_of_injective (Γ T) (I T))
  let v := H.map u.inv ≫ (ΓCochainTopCohomologyIso T (resolution T).cocomplex n).hom ≫
    (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv
  change RΓ.map (j ≫ b.inv) ≫ (H.map (R.map r.hom ≫ u.inv) ≫
    (ΓCochainTopCohomologyIso T (resolution T).cocomplex n).hom ≫
    (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv) =
    RΓ.map j ≫ (RΓ.map a.inv ≫ (H.map (R.map c ≫ u.inv) ≫
      (ΓCochainTopCohomologyIso T (resolution T).cocomplex n).hom ≫
      (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv))
  simp only [H.map_comp,Category.assoc]
  change RΓ.map (j ≫ b.inv) ≫ RΓ.map r.hom ≫ v = RΓ.map j ≫ RΓ.map a.inv ≫ RΓ.map c ≫ v
  rw [← RΓ.map_comp_assoc,← RΓ.map_comp_assoc,← RΓ.map_comp_assoc]
  simp only [Category.assoc,hAug]

#print axioms holomorphicBettiIso_eq_standardSmooth

/-- The standard constant sheaf in degree zero maps to holomorphic
forms by the actual degree-zero scalar inclusion. -/
def standardHolomorphicAugmentationPlus : singleZero (std T) ⟶ natComplexPlus (K T F) :=
  ⟨AugmentationExtension.Complex.extendAugmentation
    (MumfordUpstream.NativeHolomorphicSheafPullback.holomorphicConstantAugmentation F T)⟩

/-- The standard and holomorphic absolute comparisons agree on the
augmentation of the holomorphic de Rham complex. -/
theorem standardHolomorphicAugmentationPlus_Betti (n : ℕ) :
    ((Γ T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map
      (DerivedCategory.Plus.Q.map (standardHolomorphicAugmentationPlus T F)) ≫
      (holomorphicBettiIso T F n).hom = (singularGlobalComparison (T := T) n).hom := by
  let Q := DerivedCategory.Plus.Q (C := Sh T)
  let R := (Γ T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let i := Holomorphic.SheafComplex.inclusionSheafMap F T
  let a := standardHolomorphicAugmentationPlus T F
  let s := standardSmoothAugmentationIso T F
  have h : a ≫ natComplexMap i = standardSmoothAugmentationPlus T F := by
    apply (CochainComplex.Plus.fullyFaithfulι (Sh T)).map_injective
    let a₀ := MumfordUpstream.NativeHolomorphicSheafPullback.holomorphicConstantAugmentation F T
    let e := (extendSingleIso E (std T) 0 0 rfl).inv
    change (e ≫ extendMap a₀ E) ≫ extendMap i E = e ≫ extendMap (stdAug T F) E
    rw [Category.assoc,← extendMap_comp,
      MumfordUpstream.NativeHolomorphicSheafPullback.holomorphicConstantAugmentation_inclusion]
  have ha : Q.map a ≫ Q.map (natComplexMap i) = s.hom :=
    (Q.map_comp a (natComplexMap i)).symm.trans (congrArg Q.map h)
  rw [holomorphicBettiIso_eq_standardSmooth]
  change R.map (Q.map a) ≫ R.map (Q.map (natComplexMap i)) ≫
    R.map s.inv ≫ (singularGlobalComparison (T := T) n).hom = _
  rw [← R.map_comp_assoc,ha,← R.map_comp_assoc,s.hom_inv_id,R.map_id,Category.id_comp]

#print axioms standardHolomorphicAugmentationPlus_Betti

private theorem integrationResolutionMap_augmentation : (smoothAug T F) ≫ (integrationResolutionMap T F) = (resolution T).ι := by
  rw [← Category.assoc, IntegrationSheafMap.integrationSheafMap_augmentation,
    Smooth.SingularInjective.Integration.smoothSingularToInjective_normalization]
  rfl

private theorem holomorphicToResolutionMap_factorization :
    (holomorphicToConstantIso T F).hom ≫ (derivedIsoOfNatQuasiIso (resolution T).ι (resolution T).quasiIso).hom =
    DerivedCategory.Plus.Q.map (natComplexMap (Holomorphic.SheafComplex.inclusionSheafMap F T ≫ (integrationResolutionMap T F))) := by
  let e := derivedIsoOfNatQuasiIso (smoothAug T F)
    (DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation_quasiIso F T)
  let Q := DerivedCategory.Plus.Q (C := (Sh T))
  have hs : e.inv ≫ (derivedIsoOfNatQuasiIso (resolution T).ι (resolution T).quasiIso).hom = Q.map (natComplexMap (integrationResolutionMap T F)) := by
    apply (Iso.cancel_iso_hom_left e _ _).mp
    rw [Iso.hom_inv_id_assoc]
    change Q.map (natComplexMap (resolution T).ι) = Q.map (natComplexMap (smoothAug T F)) ≫ Q.map (natComplexMap (integrationResolutionMap T F))
    rw [← Q.map_comp, ← natComplexMap_comp, (integrationResolutionMap_augmentation T F)]
  change (Q.map (natComplexMap (Holomorphic.SheafComplex.inclusionSheafMap F T)) ≫ e.inv) ≫ _ = _
  rw [Category.assoc, hs, ← Q.map_comp, ← natComplexMap_comp]

/-- The comparison retains the ordinary integration normalization on
underived global cocycles. This formula uses the canonical section edge. -/
theorem holomorphicBettiIso_unit (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map ((Γ T).rightDerivedFunctorPlusUnit.app (natComplexPlus (K T F))) ≫
      ((holomorphicBettiIso T F) n).hom =
    ((ΓCochainTopCohomologyIso T) (K T F) n).hom ≫
      homologyMap (((S T).mapHomologicalComplex (.up ℕ)).map
        (Holomorphic.SheafComplex.inclusionSheafMap F T ≫ (integrationResolutionMap T F))) n ≫
      (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv := by
  let H := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let Q := DerivedCategory.Plus.Q (C := (Sh T))
  let Q' := DerivedCategory.Plus.Q (C := C)
  let R := (Γ T).rightDerivedFunctorPlus
  let e := (ΓCochainTopCohomologyIso T) (resolution T).cocomplex n
  let b := (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv
  let g : (K T F) ⟶ (resolution T).cocomplex := Holomorphic.SheafComplex.inclusionSheafMap F T ≫ (integrationResolutionMap T F)
  let τ := R.map ((holomorphicToConstantIso T F).hom ≫ (derivedIsoOfNatQuasiIso (resolution T).ι (resolution T).quasiIso).hom)
  let u := (Γ T).rightDerivedFunctorPlusUnit.app (I T)
  let : ∀ i, Injective ((I T).obj.X i) := (termInjective T)
  let : IsIso u := by
    simp only [u, (Γ T).rightDerivedFunctorPlusUnit_app]
    infer_instance
  have ha : τ = R.map (Q.map (natComplexMap g)) := congrArg R.map (holomorphicToResolutionMap_factorization T F)
  have hn : (Γ T).rightDerivedFunctorPlusUnit.app (natComplexPlus (K T F)) ≫ R.map (Q.map (natComplexMap g)) =
      Q'.map ((Γ T).mapCochainComplexPlus.map (natComplexMap g)) ≫ u :=
    ((Γ T).rightDerivedFunctorPlusUnit.naturality (natComplexMap g)).symm
  have h : H.map ((Γ T).rightDerivedFunctorPlusUnit.app (natComplexPlus (K T F))) ≫ H.map τ ≫ H.map (inv u) =
      H.map (Q'.map ((Γ T).mapCochainComplexPlus.map (natComplexMap g))) := by
    rw [← H.map_comp, ← H.map_comp, ha, ← Category.assoc, hn, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  unfold holomorphicBettiIso constantCohomologyToBetti
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv]
  change H.map ((Γ T).rightDerivedFunctorPlusUnit.app (natComplexPlus (K T F))) ≫
    H.map (R.map (holomorphicToConstantIso T F).hom) ≫
    H.map (R.map (derivedIsoOfNatQuasiIso (resolution T).ι (resolution T).quasiIso).hom ≫ inv u) ≫ e.hom ≫ b = _
  rw [H.map_comp]
  have hτ : H.map (R.map (holomorphicToConstantIso T F).hom) ≫
      H.map (R.map (derivedIsoOfNatQuasiIso (resolution T).ι (resolution T).quasiIso).hom) = H.map τ := by
    rw [← H.map_comp, ← R.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hτ]
  change H.map ((Γ T).rightDerivedFunctorPlusUnit.app (natComplexPlus (K T F))) ≫
    H.map τ ≫ H.map (inv u) ≫ e.hom ≫ b = _
  rw [reassoc_of% h]
  let p := H.map (Q'.map ((Γ T).mapCochainComplexPlus.map (natComplexMap g)))
  let q := ((ΓCochainTopCohomologyIso T) (K T F) n).hom
  let r := homologyMap (((S T).mapHomologicalComplex (.up ℕ)).map g) n
  have hp : p ≫ e.hom = q ≫ r := ΓCochainTopCohomologyIso_naturality T g n
  change p ≫ e.hom ≫ b = q ≫ r ≫ b
  exact (Category.assoc p e.hom b).symm.trans ((congrArg (fun w => w ≫ b) hp).trans (Category.assoc q r b))

private abbrev globalK := Holomorphic.DeRhamComplex.complex F T
private abbrev whole : Opens T := ⊤

/-- Holomorphic forms on the complement as actual sections of its form sheaf. -/
def holomorphicSheafSections : (globalK T F) ⟶ ((S T).mapHomologicalComplex (.up ℕ)).obj (K T F) := by
  let f := Holomorphic.HolomorphicPullback.pullbackCochainMap (Subtype.val : (whole T) → T)
    (contMDiff_subtype_val (I := 𝓘(ℂ, F)))
  let u := (Holomorphic.SheafComplex.complexSheafificationAdjunction T).unit.app
    (Holomorphic.Presheaf.presheafComplex F T)
  refine f ≫ { f := fun n => (u.f n).app (op (whole T)), comm' := ?_ }
  intro i j hij
  exact congrArg (fun t => t.app (op (whole T))) (u.comm i j)

theorem holomorphicSheafSections_f_apply (n : ℕ) (a : (globalK T F).X n) :
    (holomorphicSheafSections T F).f n a =
      (Holomorphic.SheafSections.holomorphicSheafSectionIso F T (whole T) n).hom
        (Holomorphic.HolomorphicPullback.pullback (Subtype.val : (whole T) → T) contMDiff_subtype_val n a) := rfl

private theorem holomorphicSheafSections_inclusion :
    (holomorphicSheafSections T F) ≫
      ((S T).mapHomologicalComplex (.up ℕ)).map (Holomorphic.SheafComplex.inclusionSheafMap F T) =
    Holomorphic.DeRhamComplex.inclusionCochainMap F T ≫
      (SheafDeRham.manifoldDeRhamGlobalSectionsIso F T).inv := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, holomorphicSheafSections_f_apply T F]
  let w := (Holomorphic.HolomorphicPullback.pullback (Subtype.val : (whole T) → T) contMDiff_subtype_val n a)
  change ((Holomorphic.SheafComplex.inclusionSheafMap F T).f n).hom.app (op (whole T))
      ((Holomorphic.SheafSections.holomorphicSheafSectionIso F T (whole T) n).hom w) =
      ((SheafDeRham.manifoldDeRhamGlobalSectionsIso F T).inv.f n)
        (Holomorphic.DeRhamComplex.inclusion F T n a)
  rw [Holomorphic.SheafSections.holomorphicSheafSectionIso_inclusion,
    SheafDeRham.manifoldDeRhamGlobalSectionsIso_inv_f_apply]
  apply (IntrinsicOpenEquivalence.intrinsicOpenFormEquiv F (whole T) n).injective
  unfold Holomorphic.LocalDescent.ambientHolomorphicInclusion
  rw [IntrinsicOpenEquivalence.intrinsicOpenFormEquiv_onOpen]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
    (Holomorphic.HolomorphicPullback.pullbackCochainMap_inclusion (Subtype.val : (whole T) → T)
      (contMDiff_subtype_val (U := (whole T))))) a

theorem holomorphicSheafSections_integration (n : ℕ) :
    homologyMap (holomorphicSheafSections T F) n ≫ homologyMap
        (((S T).mapHomologicalComplex (.up ℕ)).map
          (Holomorphic.SheafComplex.inclusionSheafMap F T ≫ (integrationResolutionMap T F))) n ≫
        (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv =
    homologyMap (Holomorphic.DeRhamComplex.inclusionCochainMap F T ≫
      OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap F T) n ≫
      (GlobalSmoothComparison.manifoldSmoothCohomologyIso F T n).inv := by
  let d := Holomorphic.DeRhamComplex.inclusionCochainMap F T
  let i := OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap F T
  let j := IntegrationInjectiveSections.smoothSingularToInjectiveSections F T
  let e := SingularInjective.singularInjectiveSectionsCohomologyIso T n
  let b := GlobalSmoothComparison.manifoldSmoothCohomologyIso F T n
  have h₀ : (holomorphicSheafSections T F) ≫ ((S T).mapHomologicalComplex (.up ℕ)).map
      (Holomorphic.SheafComplex.inclusionSheafMap F T ≫ (integrationResolutionMap T F)) = d ≫ i ≫ j := by
    rw [Functor.map_comp, ← Category.assoc, (holomorphicSheafSections_inclusion T F),
      Category.assoc]
    exact congrArg (d ≫ ·) (IntegrationInjectiveSections.smoothFormsToInjectiveSections_integration F T)
  have h₁ : b.hom ≫ homologyMap j n = e.hom := by
    rw [GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom, ← homologyMap_comp,
      IntegrationInjectiveSections.singularSmoothInjectiveSections_cohomology F T]
    rfl
  have h₂ : homologyMap j n ≫ e.inv = b.inv := by
    apply (Iso.cancel_iso_hom_left b _ _).mp
    rw [← Category.assoc, h₁, e.hom_inv_id, b.hom_inv_id]
  rw [← homologyMap_comp_assoc, h₀, ← Category.assoc d i, homologyMap_comp_assoc, h₂]


#print axioms holomorphicBettiIso_unit
#print axioms holomorphicSheafSections_integration
#print axioms holomorphicBettiIso

end
end MumfordUpstream.CanonicalHolomorphicBettiRealization
