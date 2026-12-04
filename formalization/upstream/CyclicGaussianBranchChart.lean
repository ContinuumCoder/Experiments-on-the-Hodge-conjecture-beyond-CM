import Mumford.CyclicGaussianAffineNormalization
import Mumford.CyclicGaussianSmoothCharts
import MumfordUpstream.CyclicPeriodUnbranchedScheme

/-! The explicit Gaussian affine equation, including its ramification points,
is a smooth open chart of the actual projective normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianSmoothCharts Mumford.CyclicGaussianAffineNormalization
open OAI.PiExponent.CurveNormalizationModel OAI.PiExponent.CurveZeroPole

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private def boolOption : Bool ≃ Option Unit where
  toFun | false => some () | true => none
  invFun | none => true | some _ => false
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def polynomialEquiv : MvPolynomial Bool ℂ ≃ₐ[ℂ] (Polynomial (Polynomial ℂ)) :=
  ((MvPolynomial.renameEquiv ℂ boolOption).trans (MvPolynomial.optionEquivLeft ℂ Unit)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ Unit))

private theorem polynomialEquiv_base :
    polynomialEquiv (MvPolynomial.X false) = Polynomial.C Polynomial.X := by
  simp [polynomialEquiv, boolOption]

private theorem polynomialEquiv_cover :
    polynomialEquiv (MvPolynomial.X true) = Polynomial.X := by
  simp [polynomialEquiv, boolOption]

private theorem polynomialEquiv_constant (x : ℂ) :
    polynomialEquiv (MvPolynomial.C x) = Polynomial.C (Polynomial.C x) := by
  exact polynomialEquiv.commutes x

private theorem finiteEquation_map (p : IncidenceIndex → ℂ) :
    polynomialEquiv (gaussianFiniteEquation p) = gaussianAffinePolynomial p := by
  rw [gaussianFiniteEquation_eq]
  have h : coverBranchPolynomial .gaussian p =
      ∏ i : IncidenceIndex, (Polynomial.X - Polynomial.C (p i)) := by
    simp [coverBranchPolynomial, CoverType.firstExponent, firstBranchPolynomial,
      lastBranchPolynomial, Fintype.prod_sum_type, IncidenceIndex]
  simp only [gaussianAffinePolynomial, map_sub, map_pow, polynomialEquiv_base,
    polynomialEquiv_cover, map_prod, polynomialEquiv_constant, h]

/-- Separate the base variable and covering variable in the explicit equation. -/
def gaussianCurveAffinePresentation (p : IncidenceIndex → ℂ) :
    Mumford.DoubleSolid.HypersurfaceAlgebra (gaussianFiniteEquation p) ≃ₐ[ℂ]
      GaussianAffineRing p := by
  change (MvPolynomial Bool ℂ ⧸ Ideal.span (Set.range fun _ : Unit => gaussianFiniteEquation p)) ≃ₐ[ℂ]
    ((Polynomial (Polynomial ℂ)) ⧸ Ideal.span {gaussianAffinePolynomial p})
  refine Ideal.quotientEquivAlg _ _ polynomialEquiv ?_
  rw [Ideal.map_span, ← Set.range_comp']
  simp [finiteEquation_map]

/-- The actual full finite ring of the projective normalization is smooth over (Bbb C). -/
theorem gaussianAffineRing_smooth (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Algebra.Smooth ℂ (GaussianAffineRing p) := by
  have := gaussianFiniteEquation_smooth p hp
  exact Algebra.Smooth.of_equiv (gaussianCurveAffinePresentation p)

variable (p : IncidenceIndex → ℂ)

section AffineOpen

variable [Fact (Irreducible (coverPolynomial .gaussian p))]

private abbrev baseChart := parameterChart (parameter .gaussian p) (parameter_transcendental .gaussian p)

private theorem finiteAlgebraMap :
    (algebraMap (RatFunc ℂ) (CurveField .gaussian p)).comp (algebraMap ℂ[X] (RatFunc ℂ)) =
      letI := parameterPolynomialAlgebra (parameter .gaussian p) (parameter_transcendental .gaussian p)
      algebraMap ℂ[X] (CurveField .gaussian p) :=
  parameterPolynomialMap .gaussian p

private def integralClosureBaseChartEquiv :
    integralClosure ℂ[X] (CurveField .gaussian p) ≃+* baseChart p := by
  let A₀ : Algebra ℂ[X] (CurveField .gaussian p) := inferInstance
  let A₁ := parameterPolynomialAlgebra (parameter .gaussian p) (parameter_transcendental .gaussian p)
  have hA : A₀ = A₁ :=
    Algebra.algebra_ext _ _ (fun r => RingHom.congr_fun (finiteAlgebraMap p) r)
  change @integralClosure ℂ[X] (CurveField .gaussian p) _ _ A₀ ≃+*
    @integralClosure ℂ[X] (CurveField .gaussian p) _ _ A₁
  exact
    { toFun := fun x => ⟨x.val, hA ▸ x.prop⟩
      invFun := fun x => ⟨x.val, hA.symm ▸ x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

private theorem integralClosureBaseChartEquiv_commutes (q : ℂ[X]) :
    integralClosureBaseChartEquiv p (algebraMap ℂ[X] (integralClosure ℂ[X] (CurveField .gaussian p)) q) =
      algebraMap ℂ[X] (baseChart p) q := by
  apply Subtype.ext
  exact RingHom.congr_fun (finiteAlgebraMap p) q

private def affineOpenInclusion (hp : Function.Injective p) :
    Spec (.of (GaussianAffineRing p)) ⟶ compactPeriodCurve .gaussian p hp :=
  Spec.map (CommRingCat.ofHom ((gaussianAffineIntegralClosureEquiv p hp).toRingEquiv.trans
    (integralClosureBaseChartEquiv p)).symm.toRingHom) ≫
      zeroChartInclusion (parameter .gaussian p) (parameter_transcendental .gaussian p)

private theorem affineOpenInclusion_isOpen (hp : Function.Injective p) :
    IsOpenImmersion (affineOpenInclusion p hp) := by
  let e := ((gaussianAffineIntegralClosureEquiv p hp).toRingEquiv.trans
    (integralClosureBaseChartEquiv p)).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    zeroChartInclusion (parameter .gaussian p) (parameter_transcendental .gaussian p))
  infer_instance

private theorem affineOpenGeneric_ring (hp : Function.Injective p) :
    (affineToField p).toRingHom.comp ((gaussianAffineIntegralClosureEquiv p hp).toRingEquiv.trans
      (integralClosureBaseChartEquiv p)).symm.toRingHom =
        algebraMap (baseChart p) (CurveField .gaussian p) := by
  apply RingHom.ext
  intro a
  let e := gaussianAffineIntegralClosureEquiv p hp
  let f := integralClosureBaseChartEquiv p
  change affineToField p (e.symm (f.symm a)) = (a : CurveField .gaussian p)
  change (e (e.symm (f.symm a)) : CurveField .gaussian p) = (a : CurveField .gaussian p)
  rw [AlgEquiv.apply_symm_apply]
  change (f (f.symm a) : CurveField .gaussian p) = (a : CurveField .gaussian p)
  rw [RingEquiv.apply_symm_apply]

private theorem affineOpenInclusion_range (hp : Function.Injective p) :
    Set.range (affineOpenInclusion p hp) =
      Set.range (zeroChartInclusion (parameter .gaussian p) (parameter_transcendental .gaussian p)) := by
  let e := ((gaussianAffineIntegralClosureEquiv p hp).toRingEquiv.trans
    (integralClosureBaseChartEquiv p)).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  let i := zeroChartInclusion (parameter .gaussian p) (parameter_transcendental .gaussian p)
  have hsurj : Function.Surjective j := j.homeomorph.surjective
  change Set.range (j ≫ i) = Set.range i
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨j q, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := hsurj q
    exact ⟨r, rfl⟩

private theorem affineOpenInclusion_over_projection (hp : Function.Injective p) :
    affineOpenInclusion p hp ≫ parameterCurveProjection (parameter .gaussian p) (parameter_transcendental .gaussian p) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (GaussianAffineRing p))) ≫
        OAI.PiExponent.ProjectiveLine.chartMap ℂ false := by
  unfold affineOpenInclusion
  rw [Category.assoc, zeroChart_projection, ← Category.assoc]
  congr 1
  unfold parameterChartProjection
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : ℂ[X] →+* GaussianAffineRing p => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro q
  change (gaussianAffineIntegralClosureEquiv p hp).symm ((integralClosureBaseChartEquiv p).symm
    (algebraMap ℂ[X] (baseChart p) q)) = _
  rw [← integralClosureBaseChartEquiv_commutes p q, RingEquiv.symm_apply_apply]
  exact (gaussianAffineIntegralClosureEquiv p hp).symm.commutes q

end AffineOpen

/-- The Gaussian finite chart contains the ramification over all finite branch points. -/
def compactGaussianAffineOpen (hp : Function.Injective p) :
    Spec (.of (GaussianAffineRing p)) ⟶ compactPeriodCurve .gaussian p hp := by
  letI : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  exact affineOpenInclusion p hp

theorem compactGaussianAffineOpen_isOpenImmersion (hp : Function.Injective p) :
    IsOpenImmersion (compactGaussianAffineOpen p hp) := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  exact affineOpenInclusion_isOpen p hp

/-- The actual finite chart and the compact scheme use the same generic-point map. -/
theorem compactGaussianAffineOpen_generic (hp : Function.Injective p) :
    Spec.map (CommRingCat.ofHom (affineToField p).toRingHom) ≫ compactGaussianAffineOpen p hp =
      compactPeriodGenericPoint .gaussian p hp := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  let : FiniteDimensional (IntermediateField.adjoin ℂ {parameter .gaussian p}) (CurveField .gaussian p) :=
    FiniteDimensional.of_finrank_pos (by rw [normalizedCurve_rank .gaussian p hp]; decide)
  change Spec.map (CommRingCat.ofHom (affineToField p).toRingHom) ≫ affineOpenInclusion p hp =
    parameterCurveGenericPoint (parameter .gaussian p) (parameter_transcendental .gaussian p)
  rw [parameterCurveGenericPoint_eq_zeroChart, affineOpenInclusion, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, affineOpenGeneric_ring p hp]

/-- The finite Gaussian chart covers the whole inverse image of the finite affine line. -/
theorem compactGaussianAffineOpen_range (hp : Function.Injective p) :
    Set.range (compactGaussianAffineOpen p hp) =
      (compactPeriodProjection .gaussian p hp) ⁻¹'
        Set.range (OAI.PiExponent.ProjectiveLine.chartMap ℂ false) := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  let f := parameter .gaussian p
  let hf := parameter_transcendental .gaussian p
  change Set.range (affineOpenInclusion p hp) = (parameterCurveProjection f hf) ⁻¹'
    Set.range (OAI.PiExponent.ProjectiveLine.chartMap ℂ false)
  rw [affineOpenInclusion_range]
  exact congrArg (fun U : (parameterCurve f hf).Opens => (U : Set (parameterCurve f hf)))
    (parameterCurveProjection_preimage_zero f hf).symm

theorem compactGaussianAffineOpen_over_projection (hp : Function.Injective p) :
    compactGaussianAffineOpen p hp ≫ compactPeriodProjection .gaussian p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (GaussianAffineRing p))) ≫
        OAI.PiExponent.ProjectiveLine.chartMap ℂ false := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  exact affineOpenInclusion_over_projection p hp

theorem compactGaussianAffineOpen_over_base (hp : Function.Injective p) :
    compactGaussianAffineOpen p hp ≫ compactPeriodStructureMap .gaussian p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (GaussianAffineRing p))) := by
  unfold compactPeriodStructureMap
  rw [← Category.assoc, compactGaussianAffineOpen_over_projection, Category.assoc,
    OAI.PiExponent.ProjectiveLine.chartMap_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : ℂ →+* GaussianAffineRing p => Spec.map (CommRingCat.ofHom f))
  exact (IsScalarTower.algebraMap_eq ℂ ℂ[X] (GaussianAffineRing p)).symm

#print axioms gaussianAffineRing_smooth
#print axioms compactGaussianAffineOpen_isOpenImmersion
#print axioms compactGaussianAffineOpen_range
#print axioms compactGaussianAffineOpen_generic
#print axioms compactGaussianAffineOpen_over_base

end

end MumfordUpstream.CyclicPeriodCompactCurve
