import MumfordUpstream.RationalOrdinaryBettiHomeomorphism
import MumfordUpstream.DeligneRegularBettiTransport
import MumfordUpstream.CubicFamilyInteriorCohomology
import MumfordUpstream.CubicWitnessInteriorCohomology
import MumfordUpstream.CubicWitnessFamilyFibre
import MumfordUpstream.CubicFamilyHodgeType

/-! The actual Betti restriction of the fixed and moving cubics
intertwines the canonical Deligne covering involutions. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set TopologicalSpace
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.LerayFiberRestriction
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open MumfordUpstream.RationalOrdinaryBettiHomeomorphism MumfordUpstream.DeligneRegularBettiTransport
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev j (q : CubicPlaneParameter) := cubicFamilyOpenInclusion q
private abbrev U (q : CubicPlaneParameter) := cubicFamilyRegularTop q
private abbrev I (q : CubicPlaneParameter) := injectiveResolution (constantRationalSheaf (U q))
private abbrev u (q : CubicPlaneParameter) : U q ≅ U q := TopCat.isoOfHomeo (cubicFamilyOpenInvolution q)
private abbrev v (q : CubicPlaneParameter) : cubicFamilyTop q ≅ cubicFamilyTop q := TopCat.isoOfHomeo (cubicFamilyFibreInvolution q)

local instance regularSignFamilyMetrizable (q : CubicPlaneParameter) : MetrizableSpace (U q) := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  change MetrizableSpace (cubicFamilyOpen q)
  infer_instance

private theorem moving_inclusion_equivariant (q : CubicPlaneParameter) :
    j q ≫ (v q).hom = (u q).hom ≫ j q := by ext x; rfl

/-- The actual degree-four restriction sends the canonical Deligne
involution to literal singular pullback on the moving regular open. -/
theorem cubicFamilyIH4ToRegularBetti_sign
    (q : CubicPlaneParameter) (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
      range (movingSectionAmbientPoint q.rows q.2)) (a : cubicFamilyIntersectionCohomology q 4) :
    cubicFamilyIH4ToRegularBetti q hJ (cubicFamilyIH4Sign q a) =
      Functor.singularCohomologyPullback Q (u q).inv 4 (cubicFamilyIH4ToRegularBetti q hJ a) := by
  let : StronglyLocallyContractibleSpace (U q) := cubicFamilyRegular_stronglyLocallyContractible q (le_of_eq hJ)
  let : LocallyPathConnectedSpace (U q) := inferInstance
  let t := cubicFamilySingularFibrePoint q hJ 0
  have h := firstStepToBetti_homeomorphism_of_absolute (j q) (j q)
    (cubicFamilyOpenInclusion_isOpenEmbedding q) (cubicFamilyOpenInclusion_isOpenEmbedding q)
    (I q) (I q) (u q) (v q) (moving_inclusion_equivariant q) t t
    (totalBettiSheafIso_homeomorphism (u q) (I q) (I q) (j q) (j q) 4)
  exact ConcreteCategory.congr_hom h a

private abbrev U₀ := (Opens.toTopCat compactWitnessTop).obj compactWitnessRegularOpen
private abbrev j₀ := compactWitnessRegularInclusion
private abbrev I₀ := injectiveResolution (constantRationalSheaf U₀)
private abbrev u₀ : U₀ ≅ U₀ := TopCat.isoOfHomeo compactWitnessRegularInvolution
private abbrev v₀ : compactWitnessTop ≅ compactWitnessTop := TopCat.isoOfHomeo compactWitnessInvolution

local instance regularSignWitnessMetrizable : MetrizableSpace U₀ := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  change MetrizableSpace compactWitnessRegularOpen
  infer_instance

local instance regularSignWitnessCharted : ChartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) U₀ :=
  witnessOriginalRegularPointHomeomorph.symm.chartedSpace

local instance regularSignWitnessLocallyPathConnected : LocallyPathConnectedSpace U₀ :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) U₀

local instance regularSignWitnessStrongLocalContractibility : StronglyLocallyContractibleSpace U₀ :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) U₀

theorem compactWitnessIH4ToRegularBetti_sign (a : compactWitnessIH4) :
    compactWitnessIH4ToRegularBetti (compactWitnessSignIH4 a) =
      Functor.singularCohomologyPullback Q u₀.inv 4 (compactWitnessIH4ToRegularBetti a) := by
  have h := firstStepToBetti_homeomorphism_of_absolute j₀ j₀
    compactWitnessRegularInclusion_isOpenEmbedding compactWitnessRegularInclusion_isOpenEmbedding I₀ I₀ u₀ v₀
    compactWitnessRegularInclusion_equivariant.symm compactWitnessPoint0 compactWitnessPoint0
    (totalBettiSheafIso_homeomorphism u₀ I₀ I₀ j₀ j₀ 4)
  exact ConcreteCategory.congr_hom h a

private abbrev q₀ := cubicWitnessPlaneParameter
private abbrev e : U₀ ≅ U q₀ := TopCat.isoOfHomeo cubicWitnessFamilyRegularHomeomorph
private abbrev E₀ : compactWitnessTop ≅ cubicFamilyTop q₀ := TopCat.isoOfHomeo cubicWitnessFamilyHomeomorph

theorem cubicWitnessFamilyIH4_regularTransport
    (hJ : cubicProjectiveJacobianLocus (coefficients q₀.rows q₀.2) = range (movingSectionAmbientPoint q₀.rows q₀.2))
    (a : compactWitnessIH4) :
    cubicFamilyIH4ToRegularBetti q₀ hJ (cubicWitnessFamilyIHEquiv 4 a) =
      Functor.singularCohomologyPullback Q e.inv 4 (compactWitnessIH4ToRegularBetti a) := by
  let : StronglyLocallyContractibleSpace (U q₀) := cubicFamilyRegular_stronglyLocallyContractible q₀ (le_of_eq hJ)
  let : LocallyPathConnectedSpace (U q₀) := inferInstance
  let t := cubicFamilySingularFibrePoint q₀ hJ 0
  have comm : j₀ ≫ E₀.hom = e.hom ≫ j q₀ := by ext x; rfl
  have h := firstStepToBetti_homeomorphism_of_absolute j₀ (j q₀)
    compactWitnessRegularInclusion_isOpenEmbedding (cubicFamilyOpenInclusion_isOpenEmbedding q₀) I₀ (I q₀) e E₀
    comm compactWitnessPoint0 t (totalBettiSheafIso_homeomorphism e I₀ (I q₀) j₀ (j q₀) 4)
  exact ConcreteCategory.congr_hom h a

private theorem witness_regular_inverseSignSquare : e.inv ≫ u₀.inv = (u q₀).inv ≫ e.inv := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change compactWitnessRegularInvolution.symm (cubicWitnessFamilyRegularHomeomorph.symm x) =
    cubicWitnessFamilyRegularHomeomorph.symm ((cubicFamilyOpenInvolution q₀).symm x)
  apply cubicWitnessFamilyRegularHomeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  apply (cubicFamilyOpenInvolution q₀).injective
  rw [Homeomorph.apply_symm_apply, ← cubicWitnessFamilyRegularHomeomorph_deck,
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The original fixed witness and the fibre used in the variation
carry the same negative eigenspace on their canonical Deligne groups. -/
theorem cubicWitnessFamilyIHEquiv_sign (a : compactWitnessIH4) :
    cubicWitnessFamilyIHEquiv 4 (compactWitnessSignIH4 a) =
      cubicFamilyIH4Sign q₀ (cubicWitnessFamilyIHEquiv 4 a) := by
  obtain ⟨W,_,hw,h⟩ := witness_has_certified_exact_twoSection_neighborhood
  let hJ := (h ⟨q₀,cubicWitnessPlaneParameter_mem_certified⟩ hw).1
  apply cubicFamilyIH4ToRegularBetti_injective q₀ hJ
  rw [cubicWitnessFamilyIH4_regularTransport, compactWitnessIH4ToRegularBetti_sign,
    cubicFamilyIH4ToRegularBetti_sign, cubicWitnessFamilyIH4_regularTransport]
  let c := compactWitnessIH4ToRegularBetti a
  have h₁ := Functor.singularCohomologyPullback_comp Q e.inv u₀.inv 4
  have h₂ := Functor.singularCohomologyPullback_comp Q (u q₀).inv e.inv 4
  have h₃ := congrArg (fun f => Functor.singularCohomologyPullback Q f 4) witness_regular_inverseSignSquare
  exact ConcreteCategory.congr_hom (h₁.symm.trans (h₃.trans h₂)) c

#print axioms cubicFamilyIH4ToRegularBetti_sign
#print axioms cubicWitnessFamilyIHEquiv_sign

end
end MumfordUpstream.CubicAmbientTopology
