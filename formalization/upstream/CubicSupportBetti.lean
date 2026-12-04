import MumfordUpstream.CubicNativeIHPointKernel
import OAI.AlgebraicTopology.Support.SingularSectionCohomology

/-! # Genuine relative singular cohomology computes the cubic's native support groups -/

namespace MumfordUpstream.CubicSupportBetti

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicRelativePurity
open MumfordUpstream.NativeSupportInjectiveModel MumfordUpstream.AmbientBettiComparison
open MumfordUpstream.DerivedExactTruncation
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev QMod := ModuleCat.{0} ℚ
private abbrev UQ : QMod ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance addSheafDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance ratSheafDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance additiveDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance rationalDerived : HasDerivedCategory QMod := HasDerivedCategory.standard _

/-- The derived global sections unit is invertible for bounded-below complexes
of flasque additive sheaves. -/
theorem globalUnit_isIso_of_flasque {X : TopCat.{0}} (K : CochainComplex.Plus (ASh X))
    (a : ℤ) [K.obj.IsStrictlyGE a] (hK : ∀ n, (K.obj.X n).IsFlasque) :
    IsIso ((Γ X).rightDerivedFunctorPlusUnit.app K) := by
  let F := Γ X
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  let : L.obj.IsStrictlyGE a := hL
  let ι := (InjectiveObject.ι (ASh X)).mapCochainComplexPlus
  let K' := ι.obj L
  let : K'.obj.IsStrictlyGE a := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι (ASh X)).mapHomologicalComplex (.up ℤ)).obj L.obj) a
    infer_instance
  let : QuasiIso i.hom := hi
  have hL' (n : ℤ) : (K'.obj.X n).IsFlasque := by
    let : Injective (K'.obj.X n) := (L.obj.X n).property
    exact Sheaf.InjectiveFlasque.TopCat.injective_isFlasque X _
  have hmap : QuasiIso (F.mapCochainComplexPlus.map i).hom :=
    Sheaf.FlasqueQuasiIso.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsComplex_map_quasiIso i.hom a a hK hL'
  let p := DerivedCategory.Plus.Q (C := ASh X)
  let q := DerivedCategory.Plus.Q (C := Ab)
  let : IsIso (p.map i) := Localization.inverts p (CochainComplex.Plus.quasiIso _) i hi
  let : IsIso (q.map (F.mapCochainComplexPlus.map i)) := Localization.inverts q
    (CochainComplex.Plus.quasiIso _) (F.mapCochainComplexPlus.map i) hmap
  let : IsIso (F.rightDerivedFunctorPlusUnit.app K') := inferInstance
  have e := F.rightDerivedFunctorPlusUnit.naturality i
  change q.map (F.mapCochainComplexPlus.map i) ≫ F.rightDerivedFunctorPlusUnit.app K' =
    F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (p.map i) at e
  have : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (p.map i)) := by
    rw [← e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.rightDerivedFunctorPlus.map (p.map i))

private abbrev X := ambientTop
private abbrev V := ambientComplement
private abbrev Z := Set.range witnessInclusion
private abbrev hZ : IsClosed Z := witnessInclusion_isClosedEmbedding.isClosed_range
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
private abbrev J : CochainComplex.Plus (ASh X) := ⟨I, ⟨0, inferInstance⟩⟩
private abbrev K := (DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapCochainComplexPlus.obj J

private def globalSupportedInjectiveToBetti (n : ℕ) :
    (((Γ X).mapCochainComplexPlus.obj K).obj.homology (n : ℤ)) ≅
      UQ.obj (RelativeSequence.relativeSingularCohomology Q X V n) := by
  letI : T2Space X := compactAmbient_t2Space
  letI : ∀ W : Opens X, ParacompactSpace W := compactAmbient_open_paracompact
  let e := SingularFlasqueOn.Singular.supportedSingularInjectiveHomologyIso X compactAmbient_contractibleOpenBasis V ⊤ (n : ℤ)
  let W := TopCat.of (⊤ : Opens X)
  let A : Set W := RelativeOpenSupport.relativeOpenSubspace (V : Set X) (⊤ : Opens X)
  let H := HomologicalComplex.homologyFunctor QMod (.up ℕ) n
  let dual := H.mapIso (OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles.relativeScalarCochainDualIso ℚ W A)
  let f : _ ≅ UQ.obj _ := (SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement
    X Z hZ ⊤ n).toAddCommGrpIso
  let top := H.mapIso (RelativeOpenSupport.relativeCochainPresheafTopIso Q X (V : Set X))
  exact e.symm ≪≫ f ≪≫ UQ.mapIso dual.symm ≪≫ UQ.mapIso top

/-- The native rational support cohomology of the actual compact cubic agrees
with the relative rational singular cohomology of its ambient pair. -/
def compactCubicSupportBettiIso (n : ℕ) : witnessCohomologyWithSupport (n : ℤ) ≅
    RelativeSequence.relativeSingularCohomology Q X V n := by
  let L := rationalSupportSheafComplex ambientComplementInclusion
  let e := witnessSupportHypercohomologyIso (n : ℤ)
  let f := exactDerivedCohomologyIso UQ ((derivedRationalGlobalSections X).obj L) (n : ℤ)
  let g := (forgetDerivedGammaIso X).app L ≪≫ (Γ X).rightDerivedFunctorPlus.mapIso (rationalSupportInjectiveModelForgetIso X V)
  let u := (Γ X).rightDerivedFunctorPlusUnit.app K
  let : K.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapHomologicalComplex (.up ℤ)).obj I) 0
    infer_instance
  have hu : IsIso u := globalUnit_isIso_of_flasque K 0 (fun m => by
    let : (I.X m).IsFlasque := Sheaf.InjectiveFlasque.TopCat.injective_isFlasque X _
    exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X V (I.X m))
  let H := DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
  let h := H.mapIso ((@asIso _ _ _ _ u hu).symm) ≪≫ (DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).app _
  exact rationalIsoOfAdditiveIso (UQ.mapIso e.symm ≪≫ f.symm ≪≫ H.mapIso g ≪≫ h ≪≫ globalSupportedInjectiveToBetti n)

#print axioms compactCubicSupportBettiIso

end

end MumfordUpstream.CubicSupportBetti
