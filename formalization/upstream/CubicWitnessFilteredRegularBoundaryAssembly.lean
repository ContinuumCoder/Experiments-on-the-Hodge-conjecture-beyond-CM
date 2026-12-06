import MumfordUpstream.CubicWitnessResidueAndPoleBetti
import MumfordUpstream.CubicWitnessRegularBoundaryScalar
import MumfordUpstream.CubicWitnessFullOriginalBetti

/-! A normalized regular analytic residue for the same compact lift
gives the boundary identity required by the fixed cubic pole argument. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CubicAmbientTopology CubicRegularAmbient CubicProjectiveTopology CubicAlgebraicAmbient
open CubicIntrinsicIHRelativeDeck CubicIntrinsicOddComplement CubicAnalyticJets
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev A := ambientTop
private abbrev B := ambientRegularTop
private abbrev Z := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
private abbrev O := (ambientComplement : Set A)
private abbrev i := ambientRegularOpen.inclusion'
private abbrev U := i ⁻¹' O
private abbrev k := subspaceMap i (A := U) (B := O) (fun _ hx => hx)
private abbrev e : TopCat.of (schemeComplexPoints witnessOriginalComplementOver) ≅ TopCat.of (↥U) :=
  TopCat.isoOfHomeo witnessOriginalRegularTopologicalComplement
private abbrev j := (TopCat.isoOfHomeo (X := TopCat.of (↥O))
  (Y := TopCat.of (schemeComplexPoints witnessOriginalComplementOver)) witnessOriginalComplementHomeomorph).inv
private abbrev d : Z ⟶ TopCat.of compactWitnessRegularOpen :=
  (TopCat.isoOfHomeo witnessOriginalRegularPointHomeomorph).inv
private abbrev R (K : Type) [Field K] := relativeSingularCohomologyMap (ModuleCat.of K K) i
  (A := U) (B := O) (fun _ hx => hx) 6
private abbrev G := compactWitnessIH4ToRelative compactIntrinsicIH4RelativeGermKernelEquiv
private abbrev δ := relativeCohomologyConnecting C B U 5

private theorem poleReadout_regular_of_full (p : Basic.singularCohomology C (TopCat.of (↥O)) 5) :
    Functor.singularCohomologyPullback C e.inv 5 (Functor.singularCohomologyPullback C j 5 p) =
      Functor.singularCohomologyPullback C k 5 p := by
  have h : e.hom ≫ k = j := witnessOriginalRegularTopologicalComplement_comp
  have hk : e.inv ≫ j = k := by
    rw [← h, Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp C e.inv j 5) p).symm.trans
    (congrArg (fun f => Functor.singularCohomologyPullback C f 5 p) hk)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev pole := witnessCompactLiftOriginalPoleReadout h₀ h₁ hA hdet D hD hForm
private abbrev residue := witnessCompactLiftOriginalResidueReadout h₀ h₁ hA hdet D hD hForm
private abbrev b := witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm

theorem witnessFilteredRegularPoleBoundary_of_normalizedLift
    (hTop : witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm))
    (T : Basic.singularCohomology C Z 4 →ₗ[ℂ] relativeSingularCohomology C B U 6)
    (c : ℂ) (hc : c ≠ 0)
    (hLift : ∀ w, δ (Functor.singularCohomologyPullback C e.inv 5 (pole h₀ h₁ hA hdet D hD hForm w)) =
      T (residue h₀ h₁ hA hdet D hD hForm w))
    (hNormalized : ∀ z : ComplexWitnessIH4,
      T (Functor.singularCohomologyPullback C d 4 (compactWitnessComplexIH4ToRegularBetti z)) =
        c • R ℂ (compactIntrinsicRelativeCochainChange z)) :
    WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet D hD hForm := by
  intro x a ha
  obtain ⟨w,v,hr,hp⟩ := witnessStrictLift_residue_and_pole_Betti h₀ h₁ hA hdet D hD hForm hTop a
  have hr' : residue h₀ h₁ hA hdet D hD hForm w =
      Functor.singularCohomologyPullback C d 4 (compactWitnessComplexIH4ToRegularBetti x.val) :=
    hr.trans ha
  have hp' : pole h₀ h₁ hA hdet D hD hForm w =
      Functor.singularCohomologyPullback C j 5 (ambientPoleToComplementBetti v) := hp
  refine ⟨v,c,hc,?_⟩
  have hl := hLift w
  rw [hp',poleReadout_regular_of_full,hr'] at hl
  exact hl.trans (hNormalized x.val)

theorem witnessFilteredRegularPoleBoundary_of_rationalNormalizedLift
    (hTop : witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm))
    (T : Basic.singularCohomology C Z 4 →ₗ[ℂ] relativeSingularCohomology C B U 6)
    (c : ℂ) (hc : c ≠ 0)
    (hLift : ∀ w, δ (Functor.singularCohomologyPullback C e.inv 5 (pole h₀ h₁ hA hdet D hD hForm w)) =
      T (residue h₀ h₁ hA hdet D hD hForm w))
    (hNormalized : ∀ x : compactWitnessIH4,
      T (RationalComplex.rationalToComplexCohomology Z 4
        (Functor.singularCohomologyPullback Q d 4 (compactWitnessIH4ToRegularBetti.hom x))) =
        c • rationalToComplexRelativeCohomology B U 6 (R ℚ (G x))) :
    WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet D hD hForm :=
  witnessFilteredRegularPoleBoundary_of_normalizedLift h₀ h₁ hA hdet D hD hForm
    hTop T c hc hLift (witnessRegularBoundaryScalar_extend T c hNormalized)

/-- The original regular analytic residue identity supplies the boundary
of the pole of the same compact logarithmic class. -/
theorem witnessFilteredRegularPoleBoundary_of_originalAnalyticLift
    (hTop : witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm))
    (T : Basic.singularCohomology C Z 4 →ₗ[ℂ] relativeSingularCohomology C B U 6)
    (c : ℂ) (hc : c ≠ 0)
    (hLift : ∀ w, δ (Functor.singularCohomologyPullback C e.inv 5
        (witnessStrictFullOriginalBettiReadout h₀ h₁ hA hdet D hD hForm w)) =
      T (residue h₀ h₁ hA hdet D hD hForm w))
    (hNormalized : ∀ x : compactWitnessIH4,
      T (RationalComplex.rationalToComplexCohomology Z 4
        (Functor.singularCohomologyPullback Q d 4 (compactWitnessIH4ToRegularBetti.hom x))) =
        c • rationalToComplexRelativeCohomology B U 6 (R ℚ (G x))) :
    WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet D hD hForm := by
  apply witnessFilteredRegularPoleBoundary_of_rationalNormalizedLift h₀ h₁ hA hdet D hD hForm
    hTop T c hc _ hNormalized
  intro w
  have h := hLift w
  rwa [witnessStrictFullOriginalBetti_eq_poleReadout h₀ h₁ hA hdet D hD hForm hTop w] at h

#print axioms witnessFilteredRegularPoleBoundary_of_normalizedLift
#print axioms witnessFilteredRegularPoleBoundary_of_rationalNormalizedLift
#print axioms witnessFilteredRegularPoleBoundary_of_originalAnalyticLift

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
