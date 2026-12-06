import MumfordUpstream.CdmThomBettiNormalization
import MumfordUpstream.CubicWitnessSaitoLocalization
import MumfordUpstream.GaussianCofiniteCubicFibres

/-! Apply the uniform shifted-dual comparison to the actual compact
witness and normalize its ordinary Betti realization. -/

namespace MumfordUpstream.IsolatedHypersurfaceBettiSupport

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRegularAmbient
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicNormalSupportSheaf
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicIntrinsicShiftedImageDeck
open MumfordUpstream.CubicSupportOrientationCohomology MumfordUpstream.CubicNormalizedIntrinsicDeck
open MumfordUpstream.CubicGeometricSupportTruncation MumfordUpstream.SupportedInjectiveCohomologyDeck
open MumfordUpstream.CubicSupportExcision
open MumfordUpstream.CubicSingularOrientationDeck MumfordUpstream.CubicInjectiveOrientationDeck
open MumfordUpstream.CubicDeligneShiftedOrientation MumfordUpstream.CubicIntrinsicOddComplement
open MumfordUpstream.SaitoAlgebraicBettiLocalization MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open MumfordUpstream.RelativeBettiCoefficientExtension MumfordUpstream.HodgeFiltrationVariation
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.GaussianCompactCubicChart MumfordUpstream.CubicAlgebraicDivisorGlobal
open Mumford.CubicPlaneConfiguration
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS := ambientTop.Sheaf Ab
private abbrev T := compactCubicAdditiveSupportModel
private abbrev E := ambientRegularOpen.isOpenEmbedding.sheafPullback Ab
private abbrev P := cubicWitnessPlaneParameter
private abbrev C := cubicAnalyticLocus (coefficients P.rows P.2)
private abbrev points := movingSectionAmbientPoint P.rows P.2

local instance witnessUniformAmbientT2 : T2Space ambientTop := compactAmbient_t2Space
local instance witnessUniformAmbientParacompact : ∀ W : Opens ambientTop, ParacompactSpace W :=
  compactAmbient_open_paracompact
local instance witnessUniformAmbientDerived : HasDerivedCategory AS := HasDerivedCategory.standard _
private abbrev H2 := DerivedCategory.Plus.homologyFunctor AS 2

private abbrev f₀ : compactWitnessTop ⟶ ambientTop :=
  TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev j := compactWitnessRegularInclusion
private abbrev hj := compactWitnessRegularInclusion_isOpenEmbedding
private abbrev hf := witnessInclusion_isClosedEmbedding
private abbrev τ := DerivedCategory.Plus.TStructure.t (C := AS)
private abbrev t : (τ.truncLE 5).obj T ⟶ T := (τ.truncLEι 5).app T

private def geometry :
    MarkedSupportGeometry f₀ hf j cubicAmbientProjectiveAlgebraicAtlas C points ambientRegularOpen where
  pair := compactWitnessAlgebraicPair
  ambient_eq := rfl
  points := by intro y; rfl
  hypersurface := compactWitnessAlgebraicPair_smoothProjectiveHypersurface
  whole := TopCat.isoOfHomeo cubicWitnessFamilyHomeomorph
  regular := TopCat.isoOfHomeo cubicWitnessFamilyRegularHomeomorph
  ambient := by intro z; rfl
  openSquare := by ext z; rfl
  regularSubset := by
    intro z
    exact (mem_ambientRegularOpen_iff z).trans
      ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.property⟩

private theorem positive :
    IsPositiveNormalSection f₀ hf ambientRegularOpen compactCubicDivisorOrientation := by
  intro z hz
  exact compactCubicDivisorOrientation_germ_eq_positiveNormal z ((mem_ambientRegularOpen_iff z).mp hz)

private theorem targetOrientation :
    targetNormalAugmentation ambientComplement compactAmbient_contractibleOpenBasis
        compactCubicDivisorOrientation =
      compactSupportOrientation ≫ H2.map t := by
  let h : IsIso (H2.map t) := truncLEι_cohomology_isIso T 5 2 (by decide)
  let v := compactSupportedInjectiveOrientation
  let b := (DerivedCategory.homologyFunctorFactors AS 2).app
    (supportedInjectiveComplex ambientTop ambientComplement)
  have hg : targetNormalAugmentation ambientComplement compactAmbient_contractibleOpenBasis
      compactCubicDivisorOrientation = v ≫ b.inv := by
    simp only [v, targetNormalAugmentation, compactSupportedInjectiveOrientation,
      compactSupportedSingularOrientation, compactCubicOrientationMap, Category.assoc, b]
    rfl
  rw [hg]
  change v ≫ b.inv = (v ≫ ((@asIso _ _ _ _ (H2.map t) h) ≪≫ b).inv) ≫ H2.map t
  have hInv : (@asIso _ _ _ _ (H2.map t) h).inv ≫ H2.map t = 𝟙 _ :=
    (@asIso _ _ _ _ (H2.map t) h).inv_hom_id
  simp only [Iso.trans_inv, Category.assoc, hInv, Category.comp_id]

/-- Filteredness of the intrinsic Betti support map of the compact witness. -/
def WitnessFilteredSupportComparison (H : AbsoluteIntersectionHodgeReadout)
    (L : HodgeFiltrationReadout) : Prop :=
  ∀ k : ℤ, (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H) k).map
    compactIntrinsicComplexIH4ToRelative ≤ L.onSupport compactWitnessAlgebraicPair 6 (k + 1)

/-- The uniform shifted-dual comparison implies the filtered condition
on the canonical Betti arrow of the fixed witness. -/
theorem witnessFilteredSupportComparison_of_shiftedDual
    (H : AbsoluteIntersectionHodgeReadout) (L : HodgeFiltrationReadout)
    (hCdm : ShiftedDualHodgeSupport H L) : WitnessFilteredSupportComparison H L := by
  intro k
  obtain ⟨f₁, hNormal, hTate⟩ := hCdm f₀ hf j hj cubicAmbientProjectiveAlgebraicAtlas C points
    ambientRegularOpen geometry compactAmbient_contractibleOpenBasis compactCubicDivisorOrientation positive
  let f : compactShiftedAdditiveImage ⟶ compactCubicAdditiveSupportModel := f₁
  have hN : E.map ((rationalSheafForgetConstantIso ambientTop).hom ≫ compactShiftedDeligneOrientation) ≫
      E.map (H2.map f) = E.map compactSupportOrientation ≫ E.map (H2.map t) := by
    have h : E.map ((rationalSheafForgetConstantIso ambientTop).hom ≫ compactShiftedDeligneOrientation) ≫
        E.map (H2.map f) =
      E.map (targetNormalAugmentation ambientComplement compactAmbient_contractibleOpenBasis
        compactCubicDivisorOrientation) := hNormal
    exact h.trans ((congrArg E.map targetOrientation).trans (E.map_comp _ _))
  have hF := hTate k
  change (compactWitnessHodgeFiltration (compactWitnessHodgeOfSaito H) k).map
    ((relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6).comp
      ((supportRationalMap f₀ j hj ambientComplement compactAmbient_contractibleOpenBasis 4 4 f).baseChange ℂ)) ≤
    L.onSupport compactWitnessAlgebraicPair 6 (k + 1) at hF
  rw [compactWitness_supportRationalMap f] at hF
  have hOrient : compactIntrinsicSupportHasPositiveNormalOrientation f := by
    intro x _
    let S := sheafToPresheaf (Opens.grothendieckTopology ambientRegularTop) Ab ⋙
      TopCat.Presheaf.stalkFunctor Ab x
    exact congrArg S.map hN
  rw [compactIntrinsicComplexIH4ToRelative_eq_of_normal_support f
    (compactIntrinsicSupport_hom_eq_of_regular_stalk_orientation f hOrient)]
  exact hF

/-- The universal shifted-dual assertion supplies a filtered morphism
for the fixed cubic with the required normal orientation. -/
theorem cubicWitnessSaito_oddF3_zero_of_classical_support
    (H : AbsoluteIntersectionHodgeReadout)
    (L : HodgeFiltrationReadout) (hL : LocalizationStrict L)
    (hCdm : ShiftedDualHodgeSupport H L) (A : WitnessHodgeIdealTerms)
    (hDR : L.onComplement compactWitnessAlgebraicPair 5 4 ≤ A.filteredBettiMap.hom.range) :
    pureFiltration (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter) 3 ⊓
      cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥ := by
  exact cubicWitnessSaito_oddF3_zero_of_intrinsic_localization H L hL A hDR
    ((Submodule.map_mono inf_le_left).trans (witnessFilteredSupportComparison_of_shiftedDual H L hCdm 3))

/-- One period restriction yields cofinite integral Gaussian fibres
from the uniform shifted-dual, localization and variation results. -/
theorem exists_gaussianCofiniteCubicFibres_of_classical_support
    (H : AbsoluteIntersectionHodgeReadout)
    (L : HodgeFiltrationReadout) (hL : LocalizationStrict L)
    (hCdm : WitnessFilteredSupportComparison H L)
    (A : WitnessHodgeIdealTerms)
    (hDR : L.onComplement compactWitnessAlgebraicPair 5 4 ≤ A.filteredBettiMap.hom.range)
    (e : EyralOkaIsolatedNewtonWhitneyB)
    (saito : SaitoAnalyticProjectiveIHDirectImage H) :
    ∃ r : PeriodBranchRestriction, ∀ t : CubicBranchParameter, r.certifies t →
      ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let q := gaussianCubicParameter t.points c
        c ≠ 0 ∧ Function.Injective t.points ∧ q ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (cubicCoefficientsAt t.points (c ^ 2)) =
          Set.range (movingSectionAmbientPoint q.rows q.2) ∧
        IsIntegral (cubicDivisorScheme (cubicCoefficientsAt t.points (c ^ 2))) ∧
        ∀ x : cubicFamilyIntersectionCohomology q 4, cubicFamilyIH4Sign q x = -x →
          x ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2 := by
  obtain ⟨d, hd, hGood⟩ := exists_integral_branch_open_odd_type22_of_Saito H e saito
    (cubicWitnessSaito_oddF3_zero_of_intrinsic_localization H L hL A hDR
      ((Submodule.map_mono inf_le_left).trans (hCdm 3)))
  exact exists_gaussianCofiniteCubicFibres d hd (cubicFamilyHodgeOfSaito H)
    (fun t ht => (hGood t ht).2.2.2.2)

#print axioms witnessFilteredSupportComparison_of_shiftedDual
#print axioms cubicWitnessSaito_oddF3_zero_of_classical_support
#print axioms exists_gaussianCofiniteCubicFibres_of_classical_support

end
end MumfordUpstream.IsolatedHypersurfaceBettiSupport
