import MumfordUpstream.CyclicPeriodVariety
import OAI.AlgebraicGeometry.Betti.ProjectiveCohomology

/-! The actual smooth projective normalizations have complex dimension one. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.PiExponent.CurveNormalizationModel
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private theorem compactGenericPoint_over_base :
    compactPeriodGenericPoint b p hp ≫ compactPeriodStructureMap b p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b p))) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let : FiniteDimensional (IntermediateField.adjoin ℂ {parameter b p}) (CurveField b p) :=
    FiniteDimensional.of_finrank_pos
      (by rw [normalizedCurve_rank b p hp]; cases b <;> decide)
  exact parameterCurveGenericPoint_over_base (parameter b p) (parameter_transcendental b p)

private theorem specMap_functionFieldScalar {X : Scheme} [IrreducibleSpace X]
    (f : X ⟶ Spec (.of ℂ)) :
    Spec.map (CommRingCat.ofHom (FunctionFieldScalar.functionFieldScalarMap f)) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  change Spec.map ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ (genericPoint X) (by trivial)) = _
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ]
  simp only [Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The canonical scalar structure from the scheme agrees with the scalars
of its original Kummer function field. -/
def compactPeriodFunctionFieldAlgEquiv :
    letI := FunctionFieldScalar.functionFieldScalarAlgebra (compactPeriodStructureMap b p hp)
    (compactPeriodCurve b p hp).functionField ≃ₐ[ℂ] CurveField b p := by
  let := FunctionFieldScalar.functionFieldScalarAlgebra (compactPeriodStructureMap b p hp)
  let e := compactPeriodFunctionFieldEquiv b p hp
  refine AlgEquiv.ofRingEquiv (f := e) fun c => ?_
  have hSpec : Spec.map (CommRingCat.ofHom
      (e.toRingHom.comp (FunctionFieldScalar.functionFieldScalarMap
        (compactPeriodStructureMap b p hp)))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b p))) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, specMap_functionFieldScalar, ← Category.assoc]
    exact compactGenericPoint_over_base b p hp
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec)) c

private theorem compactPeriod_transcendenceDimension :
    TranscendenceDimension.schemeTranscendenceDimension (compactPeriodStructureMap b p hp) = 1 := by
  let := FunctionFieldScalar.functionFieldScalarAlgebra (compactPeriodStructureMap b p hp)
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let : FiniteDimensional (RatFunc ℂ) (CurveField b p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux'
      (monic_X_pow_sub_C _ b.coverDegree_ne_zero))
  rw [TranscendenceDimension.schemeTranscendenceDimension_def,
    (compactPeriodFunctionFieldAlgEquiv b p hp).trdeg_eq,
    ← TranscendenceDegreeTransfer.trdeg_eq_of_isAlgebraic ℂ (RatFunc ℂ) (CurveField b p),
    ← TranscendenceDegreeTransfer.trdeg_eq_of_isFractionRing ℂ ℂ[X] (RatFunc ℂ),
    Polynomial.trdeg_of_isDomain]
  simp

theorem compactPeriod_complexDimension :
    (compactPeriodVariety b p hp).complexDimension = 1 := by
  rw [IntegralProjective.IntegralProjectiveVariety.complexDimension_eq_transcendenceDimension]
  exact compactPeriod_transcendenceDimension b p hp

theorem compactPeriod_functionFieldDifferentialDimension :
    OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension
      (compactPeriodStructureMap b p hp) = 1 := by
  let : IsProper (compactPeriodStructureMap b p hp) := compactPeriodStructureMap_isProper b p hp
  rw [← TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension]
  exact compactPeriod_transcendenceDimension b p hp

#print axioms compactPeriodFunctionFieldAlgEquiv
#print axioms compactPeriod_complexDimension

end

end MumfordUpstream.CyclicPeriodCompactCurve
