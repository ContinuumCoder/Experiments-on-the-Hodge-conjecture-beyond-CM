import MumfordUpstream.RelativeOpenCohomologyBoundary
import MumfordUpstream.LogarithmicAlgebraicRealization

/-! The supported cone comparison on a literal smooth differential form
on the complement of a closed subset in a Euclidean chart. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open MumfordUpstream.LogarithmicMeridian
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

private abbrev coeff := ModuleCat.of ℂ ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- View the original complement as an open in the ambient chart open. -/
def pairComplement (U O : Opens E) : Opens U :=
  ⟨RelativeOpenSupport.relativeOpenSubspace (X := TopCat.of E) (O : Set E) U,
    O.isOpen.preimage continuous_subtype_val⟩

/-- The actual flattening homeomorphism used by native relative
cochains, in the direction that pulls back complement forms. -/
abbrev unflattenComplement (U O : Opens E) : (U ⊓ O : Opens E) → pairComplement U O :=
  (RelativeOpenSupport.relativeOpenIntersectionHomeomorph (TopCat.of E) O U).symm

omit [FiniteDimensional ℝ E] in
theorem unflattenComplement_smooth (U O : Opens E) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (unflattenComplement U O) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_inclusion (inf_le_left : U ⊓ O ≤ U)

/-- A literal closed form in intrinsic coordinates as a class in the
ambient-open de Rham complex. -/
def openDeRhamClassOfClosedForm (V : Opens E) (n : ℕ)
    (a : ManifoldDeRham.manifoldClosedForms E V n) :
    (OpenDeRham.openManifoldDeRhamComplex E V).homology n :=
  HomologicalComplex.homologyMap (IntrinsicOpenDeRham.intrinsicOpenDeRhamIso E V).inv n
    (ManifoldDeRham.manifoldDeRhamFormClass E V n a)

theorem complementDeRhamBettiIso_apply_closedForm (U O : Opens E) (n : ℕ)
    (a : ManifoldDeRham.manifoldClosedForms E ↥(U ⊓ O : Opens E) n) :
    (complementDeRhamBettiIso U O n).hom (openDeRhamClassOfClosedForm (U ⊓ O) n a) =
      smoothClosedFormBettiClass (E := E) (X := ↥(U ⊓ O : Opens E)) n a := by
  let V := U ⊓ O
  let e := IntrinsicOpenDeRham.intrinsicOpenDeRhamIso E V
  let s := SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap E V
  let ρ := GlobalSmoothComparison.manifoldSmoothCohomologyIso E ↥V n
  let c := ManifoldDeRham.manifoldDeRhamFormClass E V n a
  have h : HomologicalComplex.homologyMap e.inv n ≫
        ManifoldOpenIntegration.manifoldOpenIntegrationCohomology E V n =
      HomologicalComplex.homologyMap s n := by
    change HomologicalComplex.homologyMap e.inv n ≫
      HomologicalComplex.homologyMap (e.hom ≫ s) n = _
    rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id_assoc]
  change ρ.inv (ManifoldOpenIntegration.manifoldOpenIntegrationCohomology E V n
      (HomologicalComplex.homologyMap e.inv n c)) = _
  exact congrArg ρ.inv (ConcreteCategory.congr_hom h c)

/-- In the native supported cone comparison the class of a literal
closed complement form is represented by its exact relative Betti
boundary, with the chart homeomorphism and sign fixed. -/
theorem closedFormConeBoundary_eq_relativeBetti (U O : Opens E) (n : ℕ)
    (a : ManifoldDeRham.manifoldClosedForms E ↥(pairComplement U O) n) :
    (deRhamConeConnectingComparisonIso U O n).hom
      (deRhamConeBoundary U O n
        (openDeRhamClassOfClosedForm (U ⊓ O) n
          (ClosedPullback.manifoldClosedFormsPullback (unflattenComplement U O)
            (unflattenComplement_smooth U O) n a))) =
    RelativeSequence.relativeCohomologyConnecting coeff (TopCat.of U)
      (pairComplement U O : Set U) n
        (smoothClosedFormBettiClass (E := E) (X := ↥(pairComplement U O)) n a) := by
  let f := unflattenComplement U O
  let hf := unflattenComplement_smooth U O
  let a' := ClosedPullback.manifoldClosedFormsPullback f hf n a
  let c := openDeRhamClassOfClosedForm (U ⊓ O) n a'
  let δ := nativeOpenConnecting U O n
  have h := ConcreteCategory.congr_hom (deRhamConeBoundary_nativeConnecting U O n) c
  change (deRhamConeConnectingComparisonIso U O n).hom (deRhamConeBoundary U O n c) =
    δ ((complementDeRhamBettiIso U O n).hom c) at h
  refine h.trans ?_
  have h' := complementDeRhamBettiIso_apply_closedForm U O n a'
  change (complementDeRhamBettiIso U O n).hom c =
    smoothClosedFormBettiClass (E := E) (X := ↥(U ⊓ O : Opens E)) n a' at h'
  refine (congrArg δ h').trans ?_
  have hn := smoothClosedFormBettiClass_pullback f hf n a
  let A := smoothClosedFormBettiClass (E := E) (X := ↥(pairComplement U O)) n a
  let e := RelativeOpenSupport.relativeOpenIntersectionCochainsIso (TopCat.of E) coeff O U
  have hn' : smoothClosedFormBettiClass (E := E) (X := ↥(U ⊓ O : Opens E)) n a' =
      HomologicalComplex.homologyMap e.hom n A := hn
  exact (congrArg δ hn').trans
    (ConcreteCategory.congr_hom (nativeOpenConnecting_pullbackIntersection U O n) A)

#print axioms closedFormConeBoundary_eq_relativeBetti

/-- The actual normalized algebraic logarithmic symbol gives the
normal Thom class in the supported de Rham comparison. -/
theorem algebraicLogarithmicConeBoundary_eq_Thom
    {A : Type} [CommRing A] [Algebra ℂ A] (U O : Opens E) (h : TopCat.of U ⟶ TopCat.of ℂ)
    (hU : Set.MapsTo h (pairComplement U O : Set U) ({0}ᶜ : Set ℂ))
    (hSmooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (logarithmicEquationRestriction h (pairComplement U O) hU))
    (φ : A →ₐ[ℂ] C(↥(pairComplement U O),ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) (u : Aˣ)
    (hEval : ∀ x : pairComplement U O, φ (u : A) x = h x.val) :
    ∃ form : ManifoldDeRham.manifoldClosedForms E ↥(pairComplement U O) 1,
      form.val = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Smooth.CochainMap.smoothFormMap φ hφ 1
          (Algebraic.Forms.formSymbol A ![(↑u⁻¹ : A),(u : A)]) ∧
      (deRhamConeConnectingComparisonIso U O 1).hom
        (deRhamConeBoundary U O 1
          (openDeRhamClassOfClosedForm (U ⊓ O) 1
            (ClosedPullback.manifoldClosedFormsPullback (unflattenComplement U O)
              (unflattenComplement_smooth U O) 1 form))) =
      rationalToComplexRelativeCohomology (TopCat.of U) (pairComplement U O : Set U) 2
        ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
          RelativeSequence.relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) h hU 2
            WindingResidue.Constructions.ExponentialCocycle.planeNormalClass) := by
  obtain ⟨form,hForm,hBoundary⟩ :=
    algebraicUnitLogarithmic_complex_Thom_boundary h (pairComplement U O) hU hSmooth φ hφ u hEval
  exact ⟨form,hForm,(closedFormConeBoundary_eq_relativeBetti U O 1 form).trans hBoundary⟩

#print axioms algebraicLogarithmicConeBoundary_eq_Thom

end
end MumfordUpstream.RelativeOpenDeRhamCone
