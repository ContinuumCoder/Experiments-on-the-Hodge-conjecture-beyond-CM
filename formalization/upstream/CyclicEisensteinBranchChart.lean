import Mumford.CyclicEisensteinFiniteChart
import MumfordUpstream.CyclicPeriodUnbranchedScheme

/-! The finite branch chart of the actual Eisenstein projective normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicEisensteinAffineNormalization
open OAI.PiExponent OAI.PiExponent.CurveNormalizationModel OAI.PiExponent.CurveZeroPole

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (p : IncidenceIndex → ℂ)

section FunctionField

variable [Fact (Irreducible (coverPolynomial .eisenstein p))]

private abbrev finiteChart := parameterChart (parameter .eisenstein p) (parameter_transcendental .eisenstein p)

private def nativeFiniteChartEquiv : integralClosure ℂ[X] (CurveField .eisenstein p) ≃+* finiteChart p := by
  let A₀ : Algebra ℂ[X] (CurveField .eisenstein p) := inferInstance
  let A₁ := parameterPolynomialAlgebra (parameter .eisenstein p) (parameter_transcendental .eisenstein p)
  have hA : A₀ = A₁ := Algebra.algebra_ext _ _ (RingHom.congr_fun (parameterPolynomialMap .eisenstein p))
  change @integralClosure ℂ[X] (CurveField .eisenstein p) _ _ A₀ ≃+*
    @integralClosure ℂ[X] (CurveField .eisenstein p) _ _ A₁
  exact
    { toFun := fun x => ⟨x.val, hA ▸ x.prop⟩
      invFun := fun x => ⟨x.val, hA.symm ▸ x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

private theorem nativeFiniteChartEquiv_commutes (q : ℂ[X]) :
    nativeFiniteChartEquiv p (algebraMap ℂ[X] (integralClosure ℂ[X] (CurveField .eisenstein p)) q) =
      algebraMap ℂ[X] (finiteChart p) q := by
  apply Subtype.ext
  exact RingHom.congr_fun (parameterPolynomialMap .eisenstein p) q

private def finiteChartIso (hp : Function.Injective p) :
    Spec (.of (EisensteinAffineRing p)) ≅ Spec (.of (finiteChart p)) :=
  Scheme.Spec.mapIso ((eisensteinAffineIntegralClosureEquiv p hp).toRingEquiv.trans
    (nativeFiniteChartEquiv p)).symm.toCommRingCatIso.op

private theorem finiteChartGeneric_ring (hp : Function.Injective p) :
    (eisensteinAffineToField p).toRingHom.comp
      (((eisensteinAffineIntegralClosureEquiv p hp).toRingEquiv.trans
        (nativeFiniteChartEquiv p)).symm.toRingHom) =
        algebraMap (finiteChart p) (CurveField .eisenstein p) := by
  apply RingHom.ext
  intro u
  change eisensteinAffineToField p ((eisensteinAffineIntegralClosureEquiv p hp).symm
    ((nativeFiniteChartEquiv p).symm u)) = (u : CurveField .eisenstein p)
  rw [← eisensteinAffineIntegralClosureEquiv_apply_val p hp, AlgEquiv.apply_symm_apply]
  rfl

end FunctionField

/-- The two-equation affine ring gives the actual normalized open above
the finite line, including the points of exponent two. -/
def compactEisensteinAffineOpen (hp : Function.Injective p) :
    Spec (.of (EisensteinAffineRing p)) ⟶ compactPeriodCurve .eisenstein p hp := by
  letI : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
  exact (finiteChartIso p hp).hom ≫ zeroChartInclusion (parameter .eisenstein p) (parameter_transcendental .eisenstein p)

theorem compactEisensteinAffineOpen_isOpenImmersion (hp : Function.Injective p) :
    IsOpenImmersion (compactEisensteinAffineOpen p hp) := by
  let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
  change IsOpenImmersion ((finiteChartIso p hp).hom ≫
    zeroChartInclusion (parameter .eisenstein p) (parameter_transcendental .eisenstein p))
  infer_instance

theorem compactEisensteinAffineOpen_generic (hp : Function.Injective p) :
    letI : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
    Spec.map (CommRingCat.ofHom (eisensteinAffineToField p).toRingHom) ≫
      compactEisensteinAffineOpen p hp = compactPeriodGenericPoint .eisenstein p hp := by
  let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
  let : FiniteDimensional (IntermediateField.adjoin ℂ {parameter .eisenstein p}) (CurveField .eisenstein p) :=
    FiniteDimensional.of_finrank_pos (by rw [normalizedCurve_rank .eisenstein p hp]; decide)
  let f := parameter .eisenstein p
  let hf := parameter_transcendental .eisenstein p
  let e := (eisensteinAffineIntegralClosureEquiv p hp).toRingEquiv.trans (nativeFiniteChartEquiv p)
  change Spec.map (CommRingCat.ofHom (eisensteinAffineToField p).toRingHom) ≫
    (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ zeroChartInclusion f hf) =
      parameterCurveGenericPoint f hf
  rw [parameterCurveGenericPoint_eq_zeroChart, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, finiteChartGeneric_ring p hp]

theorem compactEisensteinAffineOpen_range (hp : Function.Injective p) :
    Set.range (compactEisensteinAffineOpen p hp) =
      (compactPeriodProjection .eisenstein p hp) ⁻¹' Set.range (ProjectiveLine.chartMap ℂ false) := by
  let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
  let f := parameter .eisenstein p
  let hf := parameter_transcendental .eisenstein p
  let j := (finiteChartIso p hp).hom
  let i := zeroChartInclusion f hf
  have he : Set.range (j ≫ i) = Set.range i := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨j q, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨r, rfl⟩ := j.homeomorph.surjective q
      exact ⟨r, rfl⟩
  change Set.range (j ≫ i) = (parameterCurveProjection f hf) ⁻¹'
    Set.range (ProjectiveLine.chartMap ℂ false)
  rw [he]
  exact congrArg (fun U : (parameterCurve f hf).Opens => (U : Set (parameterCurve f hf)))
    (parameterCurveProjection_preimage_zero f hf).symm

theorem compactEisensteinAffineOpen_over_projection (hp : Function.Injective p) :
    compactEisensteinAffineOpen p hp ≫ compactPeriodProjection .eisenstein p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (EisensteinAffineRing p))) ≫
        ProjectiveLine.chartMap ℂ false := by
  let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
  let f := parameter .eisenstein p
  let hf := parameter_transcendental .eisenstein p
  change ((finiteChartIso p hp).hom ≫ zeroChartInclusion f hf) ≫ parameterCurveProjection f hf = _
  rw [Category.assoc, zeroChart_projection, ← Category.assoc]
  congr 1
  unfold parameterChartProjection
  let e := (eisensteinAffineIntegralClosureEquiv p hp).toRingEquiv.trans (nativeFiniteChartEquiv p)
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (finiteChart p))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (EisensteinAffineRing p)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun h : ℂ[X] →+* EisensteinAffineRing p => Spec.map (CommRingCat.ofHom h))
  apply RingHom.ext
  intro q
  change (eisensteinAffineIntegralClosureEquiv p hp).symm ((nativeFiniteChartEquiv p).symm
    (algebraMap ℂ[X] (finiteChart p) q)) = _
  rw [← nativeFiniteChartEquiv_commutes, RingEquiv.symm_apply_apply]
  exact (eisensteinAffineIntegralClosureEquiv p hp).symm.commutes q

theorem compactEisensteinAffineOpen_over_base (hp : Function.Injective p) :
    compactEisensteinAffineOpen p hp ≫ compactPeriodStructureMap .eisenstein p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (EisensteinAffineRing p))) := by
  unfold compactPeriodStructureMap
  rw [← Category.assoc, compactEisensteinAffineOpen_over_projection, Category.assoc,
    ProjectiveLine.chartMap_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun h : ℂ →+* EisensteinAffineRing p => Spec.map (CommRingCat.ofHom h))
  exact (IsScalarTower.algebraMap_eq ℂ ℂ[X] (EisensteinAffineRing p)).symm

#print axioms compactEisensteinAffineOpen_isOpenImmersion
#print axioms compactEisensteinAffineOpen_generic
#print axioms compactEisensteinAffineOpen_range
#print axioms compactEisensteinAffineOpen_over_projection
#print axioms compactEisensteinAffineOpen_over_base

end

end MumfordUpstream.CyclicPeriodCompactCurve
