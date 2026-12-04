import MumfordUpstream.FilteredHolomorphicBettiRealization
import MumfordUpstream.CubicComplementBetti

/-! The ordinary comparison for the native holomorphic complex on a
complex manifold, with the same injective singular model as the
fixed witness. -/

namespace MumfordUpstream.CanonicalHolomorphicBettiRealization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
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

private def ΓCochainTopIso (K : CochainComplex (Sh T) ℕ) :
    (((Γ T).mapHomologicalComplex (.up ℤ)).obj (K.extend E)) ≅
      (((S T).mapHomologicalComplex (.up ℕ)).obj K).extend E :=
  (NatIso.mapHomologicalComplex (ΓTopIso T) (.up ℤ)).app (K.extend E) ≪≫ Complex.Extension.mapExtendIso (S T) E K

private def ΓCochainTopCohomologyIso (K : CochainComplex (Sh T) ℕ) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj ((DerivedCategory.Plus.Q (C := C)).obj
      ((Γ T).mapCochainComplexPlus.obj (natComplexPlus K))) ≅
    (((S T).mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  (DerivedCategory.homologyFunctorFactors C (n : ℤ)).app _ ≪≫
    (HomologicalComplex.homologyFunctor C (.up ℤ) (n : ℤ)).mapIso (ΓCochainTopIso T K) ≪≫
    (((S T).mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso E (by simp [E, ComplexShape.embeddingUpIntGE])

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

#print axioms holomorphicBettiIso

end
end MumfordUpstream.CanonicalHolomorphicBettiRealization
