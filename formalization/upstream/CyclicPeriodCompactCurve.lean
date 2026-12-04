import Mumford.CyclicPeriodField
import Mathlib.FieldTheory.RatFunc.IntermediateField
import OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationProjective

/-! The finite normalized covering curves for the Gaussian and Eisenstein function fields. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.PiExponent.CurveNormalizationModel
open scoped RatFunc

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ)

def parameter : CurveField b p :=
  algebraMap (RatFunc ℂ) (CurveField b p) RatFunc.X

section Field

variable [Fact (Irreducible (coverPolynomial b p))]

private def baseEmbedding : RatFunc ℂ →ₐ[ℂ] CurveField b p :=
  IsScalarTower.toAlgHom ℂ (RatFunc ℂ) (CurveField b p)

theorem parameter_transcendental : Transcendental ℂ (parameter b p) := by
  intro h
  exact RatFunc.transcendental_X
    ((isAlgebraic_algHom_iff (baseEmbedding b p) (baseEmbedding b p).injective).mp h)

private def baseFieldEquiv :
    RatFunc ℂ ≃ₐ[ℂ] IntermediateField.adjoin ℂ {parameter b p} := by
  let L := IntermediateField.adjoin ℂ {(RatFunc.X : RatFunc ℂ)}
  have hL : L = ⊤ := RatFunc.adjoin_X
  have hImage : L.map (baseEmbedding b p) = IntermediateField.adjoin ℂ {parameter b p} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  exact (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hL.symm)).trans
    ((IntermediateField.equivMap L (baseEmbedding b p)).trans (IntermediateField.equivOfEq hImage))

private theorem baseFieldEquiv_val (x : RatFunc ℂ) :
    (baseFieldEquiv b p x : CurveField b p) = baseEmbedding b p x := by
  simp [baseFieldEquiv]

private def normalizedCurveBasis :
    Module.Basis (Fin (coverPolynomial b p).natDegree)
      (IntermediateField.adjoin ℂ {parameter b p}) (CurveField b p) :=
  let B : Module.Basis (Fin (coverPolynomial b p).natDegree) (RatFunc ℂ) (CurveField b p) :=
    AdjoinRoot.powerBasisAux' (monic_X_pow_sub_C _ b.coverDegree_ne_zero)
  B.mapCoeffs (baseFieldEquiv b p).toRingEquiv (by
    intro c x
    simp only [Algebra.smul_def]
    change (baseFieldEquiv b p c : CurveField b p) * x = baseEmbedding b p c * x
    rw [baseFieldEquiv_val])

private instance normalizedCurveFiniteDimensional :
    FiniteDimensional (IntermediateField.adjoin ℂ {parameter b p}) (CurveField b p) :=
  Module.Finite.of_basis (normalizedCurveBasis b p)

end Field

/-- Normalize the two affine charts of the projective line in the actual Kummer extension. -/
def compactPeriodCurve (hp : Function.Injective p) : Scheme := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact parameterCurve (parameter b p) (parameter_transcendental b p)

/-- The cover projection is induced by the base parameter in the function field. -/
def compactPeriodProjection (hp : Function.Injective p) :
    compactPeriodCurve b p hp ⟶ OAI.PiExponent.ProjectiveLine.projectiveLine ℂ := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact parameterCurveProjection (parameter b p) (parameter_transcendental b p)

theorem compactPeriodProjection_isFinite (hp : Function.Injective p) :
    IsFinite (compactPeriodProjection b p hp) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  change IsFinite (parameterCurveProjection (parameter b p) (parameter_transcendental b p))
  infer_instance

theorem compactPeriodProjection_isProper (hp : Function.Injective p) :
    IsProper (compactPeriodProjection b p hp) := by
  have := compactPeriodProjection_isFinite b p hp
  infer_instance

/-- The structural morphism makes the normalized cover a proper complex curve. -/
def compactPeriodStructureMap (hp : Function.Injective p) :
    compactPeriodCurve b p hp ⟶ Spec (.of ℂ) :=
  compactPeriodProjection b p hp ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ

theorem compactPeriodStructureMap_isProper (hp : Function.Injective p) :
    IsProper (compactPeriodStructureMap b p hp) := by
  have := compactPeriodProjection_isFinite b p hp
  unfold compactPeriodStructureMap
  infer_instance

instance compactPeriodCurve_isIntegral (hp : Function.Injective p) :
    IsIntegral (compactPeriodCurve b p hp) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  change IsIntegral (parameterCurve (parameter b p) (parameter_transcendental b p))
  infer_instance

/-- The function field of the actual proper scheme is the original curve extension. -/
def compactPeriodFunctionFieldEquiv (hp : Function.Injective p) :
    (compactPeriodCurve b p hp).functionField ≃+* CurveField b p := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact parameterCurveFunctionFieldEquiv (parameter b p) (parameter_transcendental b p)

theorem compactPeriodCurve_stalkDVR (hp : Function.Injective p)
    (x : compactPeriodCurve b p hp) (hx : x ≠ genericPoint (compactPeriodCurve b p hp)) :
    IsDiscreteValuationRing ((compactPeriodCurve b p hp).presheaf.stalk x) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact parameterCurve_stalkDVR (parameter b p) (parameter_transcendental b p) x hx

/-- A finite projective-space embedding over the actual complex structure map. -/
theorem compactPeriodCurve_exists_projectiveEmbedding (hp : Function.Injective p) :
    ∃ (σ : Type) (hσ : Fintype σ), letI := hσ
      ∃ j : compactPeriodCurve b p hp ⟶ OAI.PiExponent.ProjectiveO1.projectiveSpace ℂ σ,
        IsClosedImmersion j ∧
          j ≫ OAI.PiExponent.polynomialProjectiveProjection ℂ σ =
            compactPeriodStructureMap b p hp := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let f := parameter b p
  have hf : Transcendental ℂ f := parameter_transcendental b p
  change ∃ (σ : Type) (hσ : Fintype σ), letI := hσ
    ∃ j : parameterCurve f hf ⟶ OAI.PiExponent.ProjectiveO1.projectiveSpace ℂ σ,
      IsClosedImmersion j ∧
        j ≫ OAI.PiExponent.polynomialProjectiveProjection ℂ σ =
          parameterCurveStructureMap f hf
  let X := parameterCurve f hf
  let s := parameterCurveStructureMap f hf
  let : IsNoetherian X := inferInstanceAs (IsNoetherian (parameterCurve f hf))
  let : IsProper s := inferInstanceAs (IsProper (parameterCurveStructureMap f hf))
  let H := parameterCurvePolarization f hf
  obtain ⟨n, hn, σ, hσ, v, hv, hj⟩ :=
    H.ample_projective_sections_noetherian s (parameterCurvePolarization_ample f hf)
  let j := OAI.PiExponentSeshadri.Projective.sectionsMorphism
    (OAI.PiExponentSeshadri.Geometry.baseScalars s) v hv
  refine ⟨σ, hσ, j, hj, ?_⟩
  rw [← OAI.PiExponent.AmpleCohomologyFinite.projectiveBase_eq_polynomialProjectiveProjection]
  exact (OAI.PiExponentSeshadri.Projective.sectionsMorphism_over
    (OAI.PiExponentSeshadri.Geometry.baseScalars s) v hv).trans
      (OAI.PiExponentSeshadri.Projective.toSpec_scalarMap s)

/-- The rank of the extension over the subfield generated by the base parameter. -/
theorem normalizedCurve_rank (hp : Function.Injective p) :
    letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
    Module.finrank (IntermediateField.adjoin ℂ {parameter b p}) (CurveField b p) =
      b.coverDegree := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  rw [Module.finrank_eq_card_basis (normalizedCurveBasis b p), Fintype.card_fin]
  exact natDegree_X_pow_sub_C (n := b.coverDegree)
    (algebraMap ℂ[X] (RatFunc ℂ) (coverBranchPolynomial b p))

#print axioms compactPeriodProjection_isFinite
#print axioms compactPeriodProjection_isProper
#print axioms compactPeriodStructureMap_isProper
#print axioms compactPeriodFunctionFieldEquiv
#print axioms compactPeriodCurve_stalkDVR
#print axioms compactPeriodCurve_exists_projectiveEmbedding
#print axioms normalizedCurve_rank

end

end MumfordUpstream.CyclicPeriodCompactCurve
