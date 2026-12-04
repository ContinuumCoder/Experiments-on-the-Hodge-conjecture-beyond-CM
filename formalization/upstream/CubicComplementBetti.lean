import MumfordUpstream.CubicComplementDerivedSections
import MumfordUpstream.CubicAmbientSeparation
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafQuasiIso
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafSections
import OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
import OAI.AlgebraicGeometry.Comparison.Betti.IntegrationInjectiveSections
import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionMapExtension
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution

/-! # Ordinary Betti cohomology of the actual cubic complement -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev T := (Opens.toTopCat ambientTop).obj ambientComplement
private abbrev C := ModuleCat.{0} ℂ
private abbrev Sh := TopCat.Sheaf C T
private abbrev E := ComplexShape.embeddingUpIntGE 0
private def Γ : Sh ⥤ C := Sheaf.Γ (Opens.grothendieckTopology T) C

local instance : HasDerivedCategory.{1} Sh := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance : Γ.IsRightAdjoint := (constantSheafΓAdj (Opens.grothendieckTopology T) C).isRightAdjoint
local instance : Γ.Additive := Functor.additive_of_preserves_binary_products _
local instance : ChartedSpace AmbientModel T := inferInstanceAs (ChartedSpace AmbientModel (↥ambientComplement))
local instance : IsManifold 𝓘(ℂ, AmbientModel) ∞ T :=
  inferInstanceAs (IsManifold 𝓘(ℂ, AmbientModel) ∞ (↥ambientComplement))
local instance : StronglyLocallyContractibleSpace T :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace AmbientModel CompactAmbient ambientComplement
local instance : MetrizableSpace T := by
  let : MetrizableSpace CompactAmbient := MumfordUpstream.CubicAmbientSeparation.compactAmbient_metrizableSpace
  change MetrizableSpace (↥ambientComplement)
  infer_instance

private theorem extensionStrictlyGE (K : CochainComplex Sh ℕ) : CochainComplex.IsStrictlyGE (K.extend E) 0 := by
  apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
  intro n hn
  apply HomologicalComplex.isZero_extend_X
  intro i hi
  have h : (i : ℤ) = n := by simpa [E, ComplexShape.embeddingUpIntGE] using hi
  omega

private def natComplexPlus (K : CochainComplex Sh ℕ) : CochainComplex.Plus Sh :=
  ⟨K.extend E, 0, extensionStrictlyGE K⟩

private def natComplexMap {K L : CochainComplex Sh ℕ} (f : K ⟶ L) : natComplexPlus K ⟶ natComplexPlus L :=
  (CochainComplex.Plus.fullyFaithfulι Sh).preimage (HomologicalComplex.extendMap f E)

private theorem natComplexMap_comp {K L P : CochainComplex Sh ℕ} (f : K ⟶ L) (g : L ⟶ P) :
    natComplexMap (f ≫ g) = natComplexMap f ≫ natComplexMap g := by
  exact (CochainComplex.Plus.fullyFaithfulι Sh).map_injective (HomologicalComplex.extendMap_comp f g E)

private def derivedIsoOfNatQuasiIso {K L : CochainComplex Sh ℕ} (f : K ⟶ L) (hf : QuasiIso f) :
    DerivedCategory.Plus.Q.obj (natComplexPlus K) ≅ DerivedCategory.Plus.Q.obj (natComplexPlus L) := by
  let g := natComplexMap f
  have hg : QuasiIso g.hom := (HomologicalComplex.quasiIso_extendMap_iff f E).mpr hf
  letI := Localization.inverts (DerivedCategory.Plus.Q (C := Sh)) (CochainComplex.Plus.quasiIso Sh) g hg
  exact asIso (DerivedCategory.Plus.Q.map g)

private abbrev constantNat : CochainComplex Sh ℕ :=
  (CochainComplex.single₀ Sh).obj (OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf T)

private def holomorphicToConstantIso : DerivedCategory.Plus.Q.obj complementHolomorphicComplexPlus ≅
    DerivedCategory.Plus.Q.obj (natComplexPlus constantNat) :=
  derivedIsoOfNatQuasiIso (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T)
    (Holomorphic.SheafQuasiIso.inclusionSheafMap_quasiIso AmbientModel T) ≪≫
  (derivedIsoOfNatQuasiIso (DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation AmbientModel T)
    (DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation_quasiIso AmbientModel T)).symm

private abbrev resolution := SingularInjective.singularInjectiveResolution T
private abbrev I := natComplexPlus resolution.cocomplex
private abbrev S := FlasqueBiproduct.sections (⊤ : Opens T)

private def ΓTopIso : Γ ≅ S := Sheaf.ΓNatIsoSheafSections _ _ (isTerminalTop : IsTerminal (⊤ : Opens T))

def ΓCochainTopIso (K : CochainComplex Sh ℕ) :
    ((Γ.mapHomologicalComplex (.up ℤ)).obj (K.extend E)) ≅ ((S.mapHomologicalComplex (.up ℕ)).obj K).extend E :=
  (NatIso.mapHomologicalComplex ΓTopIso (.up ℤ)).app (K.extend E) ≪≫ Complex.Extension.mapExtendIso S E K

def ΓCochainTopCohomologyIso (K : CochainComplex Sh ℕ) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj ((DerivedCategory.Plus.Q (C := C)).obj
      (Γ.mapCochainComplexPlus.obj (natComplexPlus K))) ≅
    ((S.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  (DerivedCategory.homologyFunctorFactors C (n : ℤ)).app _ ≪≫
    (HomologicalComplex.homologyFunctor C (.up ℤ) (n : ℤ)).mapIso (ΓCochainTopIso K) ≪≫
    ((S.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso E (by simp [E, ComplexShape.embeddingUpIntGE])

private theorem ΓCochainTopCohomologyIso_naturality {K L : CochainComplex Sh ℕ} (f : K ⟶ L) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map ((DerivedCategory.Plus.Q (C := C)).map
      (Γ.mapCochainComplexPlus.map (natComplexMap f))) ≫ (ΓCochainTopCohomologyIso L n).hom =
    (ΓCochainTopCohomologyIso K n).hom ≫ homologyMap ((S.mapHomologicalComplex (.up ℕ)).map f) n := by
  let H := HomologicalComplex.homologyFunctor C (.up ℤ) (n : ℤ)
  let Q := DerivedCategory.Plus.Q (C := C)
  let H' := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let g := (Γ.mapCochainComplexPlus.map (natComplexMap f)).hom
  let e := DerivedCategory.homologyFunctorFactors C (n : ℤ)
  let a (P : CochainComplex Sh ℕ) := e.hom.app (Γ.mapCochainComplexPlus.obj (natComplexPlus P)).obj
  let b (P : CochainComplex Sh ℕ) := (NatIso.mapHomologicalComplex ΓTopIso (.up ℤ)).hom.app (P.extend E)
  let c (P : CochainComplex Sh ℕ) := (Complex.Extension.mapExtendIso S E P).hom
  let d (P : CochainComplex Sh ℕ) := (((S.mapHomologicalComplex (.up ℕ)).obj P).extendHomologyIso E
    (show E.f n = (n : ℤ) by simp [E, ComplexShape.embeddingUpIntGE])).hom
  let f₀ := H'.map (Q.map (Γ.mapCochainComplexPlus.map (natComplexMap f)))
  let f₁ := (S.mapHomologicalComplex (.up ℤ)).map (extendMap f E)
  let f₂ := extendMap ((S.mapHomologicalComplex (.up ℕ)).map f) E
  let f₃ := homologyMap ((S.mapHomologicalComplex (.up ℕ)).map f) n
  have h₀ : f₀ ≫ a L = a K ≫ H.map g := e.hom.naturality g
  have h₁ : g ≫ b L = b K ≫ f₁ := (NatIso.mapHomologicalComplex ΓTopIso (.up ℤ)).hom.naturality (extendMap f E)
  have h₂ : f₁ ≫ c L = c K ≫ f₂ := Complex.Extension.mapExtendIso_naturality S E f
  have h₃ : H.map f₂ ≫ d L = d K ≫ f₃ := extendHomologyIso_hom_naturality ((S.mapHomologicalComplex (.up ℕ)).map f) E
    (show E.f n = (n : ℤ) by simp [E, ComplexShape.embeddingUpIntGE])
  change f₀ ≫ (a L ≫ H.map (b L ≫ c L) ≫ d L) = (a K ≫ H.map (b K ≫ c K) ≫ d K) ≫ f₃
  rw [H.map_comp, H.map_comp]
  have h₁' : H.map g ≫ H.map (b L) = H.map (b K) ≫ H.map f₁ := by rw [← H.map_comp, h₁, H.map_comp]
  have h₂' : H.map f₁ ≫ H.map (c L) = H.map (c K) ≫ H.map f₂ := by rw [← H.map_comp, h₂, H.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₀, reassoc_of% h₁', reassoc_of% h₂', h₃]

theorem ΓCochainTopIso_hom_f (K : CochainComplex Sh ℕ) (n : ℕ) :
    (ΓCochainTopIso K).hom.f (n : ℤ) ≫
      (((S.mapHomologicalComplex (.up ℕ)).obj K).extendXIso E
        (show E.f n = (n : ℤ) by simp [E])).hom =
    Γ.map (K.extendXIso E (show E.f n = (n : ℤ) by simp [E])).hom ≫ ΓTopIso.hom.app (K.X n) := by
  let u := (K.extendXIso E (show E.f n = (n : ℤ) by simp [E])).hom
  change (ΓTopIso.hom.app ((K.extend E).X (n : ℤ)) ≫ (Complex.Extension.mapExtendIso S E K).hom.f (n : ℤ)) ≫ _ = _
  rw [Category.assoc, ResolutionMapExtension.Complex.mapExtendIso_hom_f]
  exact (ΓTopIso.hom.naturality u).symm

private theorem termInjective (i : ℤ) : Injective (I.obj.X i) := by
  by_cases hi : 0 ≤ i
  · let j := i.toNat
    have h : E.f j = i := by simp [E, ComplexShape.embeddingUpIntGE, j, Int.toNat_of_nonneg hi]
    exact Injective.of_iso (resolution.cocomplex.extendXIso E h).symm (inferInstance : Injective (resolution.cocomplex.X j))
  · have hZ : IsZero (I.obj.X i) := by
      apply HomologicalComplex.isZero_extend_X
      intro j hj
      have h : (j : ℤ) = i := by simpa [E, ComplexShape.embeddingUpIntGE] using hj
      omega
    exact hZ.injective

private def constantCohomologyToBetti (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj
      (Γ.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (natComplexPlus constantNat))) ≅
    Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n := by
  let H := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let enc := derivedIsoOfNatQuasiIso resolution.ι resolution.quasiIso
  let u := Γ.rightDerivedFunctorPlusUnit.app I
  let L : CochainComplex (InjectiveObject Sh) ℤ := HomologicalComplex.liftObjectProperty _ I.obj termInjective
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι Sh)]
    exact extensionStrictlyGE resolution.cocomplex
  let J : CochainComplex.Plus (InjectiveObject Sh) := ⟨L, 0, hL⟩
  have hu : IsIso u := by
    change IsIso (Γ.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι Sh).mapCochainComplexPlus.obj J))
    infer_instance
  exact H.mapIso (Γ.rightDerivedFunctorPlus.mapIso enc ≪≫ (@asIso _ _ _ _ u hu).symm) ≪≫
    ΓCochainTopCohomologyIso resolution.cocomplex n ≪≫
    (SingularInjective.singularInjectiveSectionsCohomologyIso T n).symm

/-- The holomorphic de Rham hypercohomology of the actual complement agrees
with its complex singular cohomology in every degree. -/
def complementHolomorphicBettiIso (n : ℕ) :
    (complementHolomorphicHypercohomology (n : ℤ)).obj complementHolomorphicComplexPlus ≅
    Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n :=
  (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).mapIso (Γ.rightDerivedFunctorPlus.mapIso holomorphicToConstantIso) ≪≫
    constantCohomologyToBetti n

private abbrev K : CochainComplex Sh ℕ := Holomorphic.SheafComplex.sheafComplex AmbientModel T
private abbrev smoothAug := DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation AmbientModel T
private abbrev integrationResolutionMap := IntegrationSheafMap.integrationSheafMap AmbientModel T ≫
  Smooth.SingularInjective.Integration.smoothSingularToInjective AmbientModel T

private theorem integrationResolutionMap_augmentation : smoothAug ≫ integrationResolutionMap = resolution.ι := by
  rw [← Category.assoc, IntegrationSheafMap.integrationSheafMap_augmentation,
    Smooth.SingularInjective.Integration.smoothSingularToInjective_normalization]
  rfl

private theorem holomorphicToResolutionMap_factorization :
    holomorphicToConstantIso.hom ≫ (derivedIsoOfNatQuasiIso resolution.ι resolution.quasiIso).hom =
    DerivedCategory.Plus.Q.map (natComplexMap (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T ≫ integrationResolutionMap)) := by
  let e := derivedIsoOfNatQuasiIso smoothAug
    (DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation_quasiIso AmbientModel T)
  let Q := DerivedCategory.Plus.Q (C := Sh)
  have hs : e.inv ≫ (derivedIsoOfNatQuasiIso resolution.ι resolution.quasiIso).hom = Q.map (natComplexMap integrationResolutionMap) := by
    apply (Iso.cancel_iso_hom_left e _ _).mp
    rw [Iso.hom_inv_id_assoc]
    change Q.map (natComplexMap resolution.ι) = Q.map (natComplexMap smoothAug) ≫ Q.map (natComplexMap integrationResolutionMap)
    rw [← Q.map_comp, ← natComplexMap_comp, integrationResolutionMap_augmentation]
  change (Q.map (natComplexMap (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T)) ≫ e.inv) ≫ _ = _
  rw [Category.assoc, hs, ← Q.map_comp, ← natComplexMap_comp]

/-- The comparison retains the ordinary integration normalization on
underived global cocycles. This formula uses the canonical section edge. -/
theorem complementHolomorphicBettiIso_unit_injective (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map (Γ.rightDerivedFunctorPlusUnit.app (natComplexPlus K)) ≫
      (complementHolomorphicBettiIso n).hom =
    (ΓCochainTopCohomologyIso K n).hom ≫
      homologyMap ((S.mapHomologicalComplex (.up ℕ)).map
        (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T ≫ integrationResolutionMap)) n ≫
      (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv := by
  let H := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let Q := DerivedCategory.Plus.Q (C := Sh)
  let Q' := DerivedCategory.Plus.Q (C := C)
  let R := Γ.rightDerivedFunctorPlus
  let e := ΓCochainTopCohomologyIso resolution.cocomplex n
  let b := (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv
  let g : K ⟶ resolution.cocomplex := Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T ≫ integrationResolutionMap
  let τ := R.map (holomorphicToConstantIso.hom ≫ (derivedIsoOfNatQuasiIso resolution.ι resolution.quasiIso).hom)
  let u := Γ.rightDerivedFunctorPlusUnit.app I
  let : ∀ i, Injective (I.obj.X i) := termInjective
  let : IsIso u := by
    simp only [u, Γ.rightDerivedFunctorPlusUnit_app]
    infer_instance
  have ha : τ = R.map (Q.map (natComplexMap g)) := congrArg R.map holomorphicToResolutionMap_factorization
  have hn : Γ.rightDerivedFunctorPlusUnit.app (natComplexPlus K) ≫ R.map (Q.map (natComplexMap g)) =
      Q'.map (Γ.mapCochainComplexPlus.map (natComplexMap g)) ≫ u :=
    (Γ.rightDerivedFunctorPlusUnit.naturality (natComplexMap g)).symm
  have h : H.map (Γ.rightDerivedFunctorPlusUnit.app (natComplexPlus K)) ≫ H.map τ ≫ H.map (inv u) =
      H.map (Q'.map (Γ.mapCochainComplexPlus.map (natComplexMap g))) := by
    rw [← H.map_comp, ← H.map_comp, ha, ← Category.assoc, hn, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  unfold complementHolomorphicBettiIso constantCohomologyToBetti
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv]
  change H.map (Γ.rightDerivedFunctorPlusUnit.app (natComplexPlus K)) ≫
    H.map (R.map holomorphicToConstantIso.hom) ≫
    H.map (R.map (derivedIsoOfNatQuasiIso resolution.ι resolution.quasiIso).hom ≫ inv u) ≫ e.hom ≫ b = _
  rw [H.map_comp]
  have hτ : H.map (R.map holomorphicToConstantIso.hom) ≫
      H.map (R.map (derivedIsoOfNatQuasiIso resolution.ι resolution.quasiIso).hom) = H.map τ := by
    rw [← H.map_comp, ← R.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hτ]
  change H.map (Γ.rightDerivedFunctorPlusUnit.app (natComplexPlus K)) ≫
    H.map τ ≫ H.map (inv u) ≫ e.hom ≫ b = _
  rw [reassoc_of% h]
  let p := H.map (Q'.map (Γ.mapCochainComplexPlus.map (natComplexMap g)))
  let q := (ΓCochainTopCohomologyIso K n).hom
  let r := homologyMap ((S.mapHomologicalComplex (.up ℕ)).map g) n
  have hp : p ≫ e.hom = q ≫ r := ΓCochainTopCohomologyIso_naturality g n
  change p ≫ e.hom ≫ b = q ≫ r ≫ b
  exact (Category.assoc p e.hom b).symm.trans ((congrArg (fun w => w ≫ b) hp).trans (Category.assoc q r b))

private abbrev globalK := Holomorphic.DeRhamComplex.complex AmbientModel T
private abbrev whole : Opens T := ⊤

/-- Holomorphic forms on the complement as actual sections of its form sheaf. -/
def complementHolomorphicSheafSections : globalK ⟶ (S.mapHomologicalComplex (.up ℕ)).obj K := by
  let f := Holomorphic.HolomorphicPullback.pullbackCochainMap (Subtype.val : whole → T)
    (contMDiff_subtype_val (I := 𝓘(ℂ, AmbientModel)))
  let u := (Holomorphic.SheafComplex.complexSheafificationAdjunction T).unit.app
    (Holomorphic.Presheaf.presheafComplex AmbientModel T)
  refine f ≫ { f := fun n => (u.f n).app (op whole), comm' := ?_ }
  intro i j hij
  exact congrArg (fun t => t.app (op whole)) (u.comm i j)

theorem complementHolomorphicSheafSections_f_apply (n : ℕ) (a : globalK.X n) :
    complementHolomorphicSheafSections.f n a =
      (Holomorphic.SheafSections.holomorphicSheafSectionIso AmbientModel T whole n).hom
        (Holomorphic.HolomorphicPullback.pullback (Subtype.val : whole → T) contMDiff_subtype_val n a) := rfl

private theorem complementHolomorphicSheafSections_inclusion :
    complementHolomorphicSheafSections ≫
      (S.mapHomologicalComplex (.up ℕ)).map (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T) =
    Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel T ≫
      (SheafDeRham.manifoldDeRhamGlobalSectionsIso AmbientModel T).inv := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, complementHolomorphicSheafSections_f_apply]
  let w := (Holomorphic.HolomorphicPullback.pullback (Subtype.val : whole → T) contMDiff_subtype_val n a)
  change ((Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T).f n).hom.app (op whole)
      ((Holomorphic.SheafSections.holomorphicSheafSectionIso AmbientModel T whole n).hom w) =
      ((SheafDeRham.manifoldDeRhamGlobalSectionsIso AmbientModel T).inv.f n)
        (Holomorphic.DeRhamComplex.inclusion AmbientModel T n a)
  rw [Holomorphic.SheafSections.holomorphicSheafSectionIso_inclusion,
    SheafDeRham.manifoldDeRhamGlobalSectionsIso_inv_f_apply]
  apply (IntrinsicOpenEquivalence.intrinsicOpenFormEquiv AmbientModel whole n).injective
  unfold Holomorphic.LocalDescent.ambientHolomorphicInclusion
  rw [IntrinsicOpenEquivalence.intrinsicOpenFormEquiv_onOpen]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
    (Holomorphic.HolomorphicPullback.pullbackCochainMap_inclusion (Subtype.val : whole → T)
      (contMDiff_subtype_val (U := whole)))) a

theorem complementHolomorphicSheafSections_integration (n : ℕ) :
    homologyMap complementHolomorphicSheafSections n ≫ homologyMap
        ((S.mapHomologicalComplex (.up ℕ)).map
          (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T ≫ integrationResolutionMap)) n ≫
        (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv =
    homologyMap (Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel T ≫
      OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap AmbientModel T) n ≫
      (GlobalSmoothComparison.manifoldSmoothCohomologyIso AmbientModel T n).inv := by
  let d := Holomorphic.DeRhamComplex.inclusionCochainMap AmbientModel T
  let i := OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap AmbientModel T
  let j := IntegrationInjectiveSections.smoothSingularToInjectiveSections AmbientModel T
  let e := SingularInjective.singularInjectiveSectionsCohomologyIso T n
  let b := GlobalSmoothComparison.manifoldSmoothCohomologyIso AmbientModel T n
  have h₀ : complementHolomorphicSheafSections ≫ (S.mapHomologicalComplex (.up ℕ)).map
      (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel T ≫ integrationResolutionMap) = d ≫ i ≫ j := by
    rw [Functor.map_comp, ← Category.assoc, complementHolomorphicSheafSections_inclusion,
      Category.assoc]
    exact congrArg (d ≫ ·) (IntegrationInjectiveSections.smoothFormsToInjectiveSections_integration AmbientModel T)
  have h₁ : b.hom ≫ homologyMap j n = e.hom := by
    rw [GlobalSmoothComparison.manifoldSmoothCohomologyIso_hom, ← homologyMap_comp,
      IntegrationInjectiveSections.singularSmoothInjectiveSections_cohomology AmbientModel T]
    rfl
  have h₂ : homologyMap j n ≫ e.inv = b.inv := by
    apply (Iso.cancel_iso_hom_left b _ _).mp
    rw [← Category.assoc, h₁, e.hom_inv_id, b.hom_inv_id]
  rw [← homologyMap_comp_assoc, h₀, ← Category.assoc d i, homologyMap_comp_assoc, h₂]

/-- The native map of pole forms to ordinary Betti cohomology. -/
def ambientPoleToComplementBetti : (ambientHypercohomology 5).obj ambientPoleComplex ⟶
    Basic.singularCohomology (ModuleCat.of ℂ ℂ) T 5 :=
  ambientPoleToComplementHypercohomology ≫ (complementHolomorphicBettiIso 5).hom

#print axioms complementHolomorphicBettiIso
#print axioms complementHolomorphicBettiIso_unit_injective
#print axioms complementHolomorphicSheafSections_integration
#print axioms ambientPoleToComplementBetti

end

end MumfordUpstream.CubicAmbientTopology
