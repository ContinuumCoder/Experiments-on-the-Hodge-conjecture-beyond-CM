import MumfordUpstream.CubicWitnessRegularPoleRange
import MumfordUpstream.CubicRelativePointCoefficients
import MumfordUpstream.RelativeCochainCoefficientExtension
import Mumford.OddHodgeQuotientLift

/-! The odd intrinsic support class can be complexified by the literal
relative cochain map. Its comparison with a pole uses only ordinary
localization and the two actual relative point germs. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory TopologicalSpace Set
open Mumford (rationalOddPart)
open CubicAmbientTopology CubicProjectiveTopology CubicRegularAmbient
open CubicIntrinsicIHRelativeDeck CubicOddRelativeCohomology CubicAnalyticJets CubicSingularRelativeKernel
open CubicRelativePointSigns
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev A := ambientTop
private abbrev O := (ambientComplement : Set A)
private abbrev i := ambientRegularOpen.inclusion'
private abbrev U := i ⁻¹' O
private abbrev k := subspaceMap i (A := U) (B := O) (fun _ hx => hx)
private abbrev R := relativeSingularCohomologyMap C i (A := U) (B := O) (fun _ hx => hx) 6
private abbrev d (K : Type) [Field K] := relativeCohomologyConnecting (ModuleCat.of K K) A O 5
private abbrev e := compactIntrinsicIH4RelativeGermKernelEquiv
private abbrev f := compactWitnessIH4ToRelative e
private abbrev s := compactWitnessSignIH4.toLinearMap
private abbrev p := rationalOddPart s

/-- The actual cochain scalar change of the normalized intrinsic comparison. -/
def compactIntrinsicRelativeCochainChange : ComplexWitnessIH4 →ₗ[ℂ] WitnessRelativeBetti6 :=
  (relativeCochainCoefficientExtension A O 6).comp (f.baseChange ℂ)

theorem compactIntrinsicRelativeCochainChange_germ (j : Fin 2) (x : ComplexWitnessIH4) :
    compactRelativeComplexPointGerm j 6 (compactIntrinsicRelativeCochainChange x) = 0 := by
  let V := compactCubicRelativeGermKernel
  have hV (v) (hv : v ∈ V) : compactRelativePointGerm j 6 v = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) j
  have h := compactRelativeComplexPointGerm_zero_of_cochainExtension j V hV (e.toLinearMap.baseChange ℂ x)
  change compactRelativeComplexPointGerm j 6 (relativeCochainCoefficientExtension A O 6
    ((V.subtype.comp e.toLinearMap).baseChange ℂ x)) = 0
  rw [LinearMap.baseChange_comp,LinearMap.comp_apply]
  exact h

theorem compactIntrinsicRelativeCochainChange_deck (x : ComplexWitnessIH4) :
    actualDeckOnDegreeSix ℂ (compactIntrinsicRelativeCochainChange x) =
      compactIntrinsicRelativeCochainChange (compactWitnessSignComplexIH4 x) := by
  let g : A ⟶ A := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
  let hg : MapsTo g O O := fun z hz => (ambientComplementSignHomeomorphism ⟨z,hz⟩).property
  have h : (actualDeckOnDegreeSix ℚ).hom.comp f = f.comp s := by
    apply LinearMap.ext
    exact fun y => (compactIntrinsicIH4RelativeGermKernelEquiv_deck y).symm
  change relativeSingularCohomologyMap C g hg 6 (relativeCochainCoefficientExtension A O 6 (f.baseChange ℂ x)) =
    relativeCochainCoefficientExtension A O 6 (f.baseChange ℂ (s.baseChange ℂ x))
  rw [relativeCochainCoefficientExtension_pullback]
  apply congrArg (relativeCochainCoefficientExtension A O 6)
  change ((relativeSingularCohomologyMap Q g hg 6).hom.baseChange ℂ) (f.baseChange ℂ x) =
    f.baseChange ℂ (s.baseChange ℂ x)
  simp only [← LinearMap.comp_apply,← LinearMap.baseChange_comp]
  exact congrArg (fun m => m.baseChange ℂ x) h

private theorem rationalProjection_odd (x : compactWitnessIH4) : s (p x) = -p x := by
  have h : s (s x) = x := compactWitnessSignIH4_involutive x
  change s ((2 : ℚ)⁻¹ • (x - s x)) = -((2 : ℚ)⁻¹ • (x - s x))
  rw [map_smul,map_sub,h,← smul_neg,neg_sub]

private def rationalOddRelative : compactWitnessIH4 →ₗ[ℚ] actualRelativeOddSix ℚ :=
  (f.comp p).codRestrict _ fun x => (mem_negativeSubmodule _ _).mpr (by
    change actualDeckOnDegreeSix ℚ (f (p x)) = -f (p x)
    rw [← show f (s (p x)) = actualDeckOnDegreeSix ℚ (f (p x)) from
      compactIntrinsicIH4RelativeGermKernelEquiv_deck (p x),rationalProjection_odd,map_neg])

private def rationalOddComplement : compactWitnessIH4 →ₗ[ℚ] Basic.singularCohomology Q (TopCat.of O) 5 :=
  (Submodule.subtype _).comp ((compactCubicScalarOddRelativeEquiv ℚ).symm.toLinearMap.comp rationalOddRelative)

private theorem rationalOddComplement_connecting :
    (d ℚ).hom.comp rationalOddComplement = f.comp p := by
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val ((compactCubicScalarOddRelativeEquiv ℚ).apply_symm_apply (rationalOddRelative x))

private theorem complexProjection_fixes (x : compactWitnessOddIH4) : p.baseChange ℂ x.val = x.val := by
  have h₀ : compactWitnessSignComplexIH4 x.val = -x.val :=
    eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp x.property)
  have h : s.baseChange ℂ x.val = -x.val := h₀
  simp only [p,rationalOddPart,LinearMap.baseChange_smul,LinearMap.baseChange_sub,
    LinearMap.baseChange_id,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,h]
  rw [sub_neg_eq_add,← two_smul ℚ x.val,smul_smul]
  norm_num

/-- The normalized cochain scalar change is injective on the odd
intersection space, via the ordinary complement in degree five. -/
theorem compactIntrinsicRelativeCochainChange_odd_injective :
    Function.Injective (fun x : compactWitnessOddIH4 => compactIntrinsicRelativeCochainChange x.val) := by
  let b := rationalOddComplement.baseChange ℂ
  let γ := singularCohomologyComplexification (TopCat.of O) 5
  have hf (z : compactWitnessOddIH4) : ((d ℚ).hom.baseChange ℂ) (b z.val) = f.baseChange ℂ z.val := by
    change ((d ℚ).hom.baseChange ℂ) (rationalOddComplement.baseChange ℂ z.val) = _
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,rationalOddComplement_connecting,
      LinearMap.baseChange_comp,LinearMap.comp_apply,complexProjection_fixes]
  have he (x : compactWitnessOddIH4) :
      compactIntrinsicRelativeCochainChange x.val = d ℂ (γ (b x.val)) := by
    have h := relativeCochainCoefficientExtension_connecting A O 5 (b x.val)
    change relativeCochainCoefficientExtension A O 6 (((d ℚ).hom.baseChange ℂ) (b x.val)) = _ at h
    rw [hf x] at h
    exact h
  intro x y h
  have hγ : γ (b x.val) = γ (b y.val) := by
    have hD : Mono (d ℂ) := (relativeCohomology_exact_subspace C A O 5).mono_g
      ((compactAmbientScalarBetti_five_isZero ℂ).eq_zero_of_src _)
    exact (ModuleCat.mono_iff_injective _).mp hD ((he x).symm.trans (h.trans (he y)))
  have hb : b x.val = b y.val :=
    singularCohomologyComplexification_injective_of_dualEvaluation _ _ hγ
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  apply Subtype.ext
  apply Module.Flat.lTensor_preserves_injective_linearMap f (compactWitnessIH4ToRelative_injective e)
  exact (hf x).symm.trans ((congrArg ((d ℚ).hom.baseChange ℂ) hb).trans (hf y))

/-- The ordinary comparison on the regular pair is enough to kill an odd
intersection class by the two point germs of a constrained pole. -/
theorem witnessIntrinsicOdd_eq_zero_of_regular_cochain_boundary
    (x : compactWitnessOddIH4) (v : WitnessPoleHypercohomology5)
    (c : ℂ) (hc : c ≠ 0)
    (h : relativeCohomologyConnecting C ambientRegularTop U 5
        (Functor.singularCohomologyPullback C k 5 (ambientPoleToComplementBetti v)) =
      c • R (compactIntrinsicRelativeCochainChange x.val)) : x = 0 := by
  let y := compactIntrinsicRelativeCochainChange x.val
  let : IsIso R := ambientCubicRelativeRestriction_isIso ℂ 6 (by decide)
  have hr := ConcreteCategory.congr_hom
    (relativeCohomologyConnecting_naturality C i (A := U) (B := O) (fun _ hx => hx) 5)
    (ambientPoleToComplementBetti v)
  have hv : ambientPoleToRelativeBetti v = c • y := by
    apply (ConcreteCategory.bijective_of_isIso R).injective
    exact (hr.trans h).trans (R.hom.map_smul c y).symm
  have hs : compactWitnessSignComplexIH4 x.val = -x.val :=
    eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp x.property)
  have hd : actualDeckOnDegreeSix ℂ y = -y := by
    change actualDeckOnDegreeSix ℂ (compactIntrinsicRelativeCochainChange x.val) = _
    rw [compactIntrinsicRelativeCochainChange_deck,hs,map_neg]
  have ho : actualDeckOnDegreeSix ℂ (ambientPoleToRelativeBetti v) = -ambientPoleToRelativeBetti v := by
    rw [hv,map_smul,hd,smul_neg]
  have hg (j : Fin 2) : compactRelativeComplexPointGerm j 6 (ambientPoleToRelativeBetti v) = 0 := by
    rw [hv,map_smul]
    change c • compactRelativeComplexPointGerm j 6 (compactIntrinsicRelativeCochainChange x.val) = 0
    rw [compactIntrinsicRelativeCochainChange_germ,smul_zero]
  have h0 := witnessRelativePoleClass_eq_zero_of_odd_germs v ho hg
  rw [hv] at h0
  apply compactIntrinsicRelativeCochainChange_odd_injective
  change y = compactIntrinsicRelativeCochainChange 0
  rw [map_zero]
  exact (smul_eq_zero.mp h0).resolve_left hc

#print axioms compactIntrinsicRelativeCochainChange_odd_injective
#print axioms witnessIntrinsicOdd_eq_zero_of_regular_cochain_boundary

end
end MumfordUpstream.CubicIntrinsicOddComplement
