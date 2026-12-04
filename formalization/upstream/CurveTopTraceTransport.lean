import OAI.AlgebraicGeometry.HodgeConjecture.TopTrace
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs

/-! A marking of compact complex curves compares their actual top
trace functionals by one nonzero real scalar. -/

namespace MumfordUpstream.CurveTopTraceTransport

open CategoryTheory
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.TopTrace.CM.SurfaceConstruction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem complexH2_finrank (V : IntegralProjectiveVariety)
    [PathConnectedSpace V.analyticSpace] (hV : V.complexDimension = 1) :
    Module.finrank ℂ (V.complexCohomology 2) = 1 := by
  have h := rationalTop_finrank V
  rw [hV] at h
  let : FiniteDimensional ℚ (V.rationalCohomology 2) := rationalCohomology_finiteDimensional V _
  rw [← (bettiComplexificationEquiv V 2).finrank_eq]
  exact (Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := V.rationalCohomology 2)).trans h

private theorem trace_apply_ne_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : E →ₗ[ℂ] ℂ) (hf : f ≠ 0) (hOne : Module.finrank ℂ E = 1) {x : E} (hx : x ≠ 0) :
    f x ≠ 0 := by
  intro hz
  apply hf
  apply LinearMap.ext
  intro y
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hOne y
  simp [hz]

/-- The comparison scalar is real because the top-degree maps commute
with rational coefficient extension and the traces are real there. -/
theorem compare_curveTopTraces (V W : IntegralProjectiveVariety)
    [PathConnectedSpace V.analyticSpace] [PathConnectedSpace W.analyticSpace]
    (hV : V.complexDimension = 1) (hW : W.complexDimension = 1)
    (hTV : fubiniStudyTopTrace V 0 ≠ 0) (hTW : fubiniStudyTopTrace W 0 ≠ 0)
    (g : schemePointSpace V.toOver ≃ₜ schemePointSpace W.toOver) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ x : W.complexCohomology 2,
      fubiniStudyTopTrace V 0 (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ)
        (TopCat.isoOfHomeo g).hom 2 x) = (r : ℂ) * fubiniStudyTopTrace W 0 x := by
  let P := schemePointSpace V.toOver
  let Q := schemePointSpace W.toOver
  let e : P ≅ Q := TopCat.isoOfHomeo g
  let f := Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) e.hom 2
  have hFin : Module.finrank ℚ (W.rationalCohomology 2) = 1 := by
    have h := rationalTop_finrank W
    rw [hW] at h
    exact h
  obtain ⟨v, hv, _⟩ := finrank_eq_one_iff'.mp hFin
  let x := W.rationalCohomologyInclusion 2 v
  have hX : x ≠ 0 := by
    intro h
    have h' : x = W.rationalCohomologyInclusion 2 0 := h.trans (map_zero _).symm
    exact hv (W.rationalCohomologyInclusion_injective 2 h')
  let : IsIso f := ((Functor.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) 2).mapIso e.op).isIso_hom
  have hFx : f x ≠ 0 := by
    intro h
    have h0 : f 0 = 0 := map_zero f.hom
    exact hX ((ConcreteCategory.bijective_of_isIso f).injective (h.trans h0.symm))
  let a := fubiniStudyTopTrace V 0 (f x)
  let c := fubiniStudyTopTrace W 0 x
  have hA : a ≠ 0 := trace_apply_ne_zero _ hTV (complexH2_finrank V hV) hFx
  have hC : c ≠ 0 := trace_apply_ne_zero _ hTW (complexH2_finrank W hW) hX
  have hReal := ConcreteCategory.congr_hom
      (RationalComplex.rationalToComplexCohomology_naturality e.hom 2) v
  change V.rationalCohomologyInclusion 2
    (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) e.hom 2 v) = f x at hReal
  have haI : a.im = 0 := by
    change (fubiniStudyTopTrace V 0 (f x)).im = 0
    rw [← hReal]
    exact fubiniStudyTopTrace_rational_real V 0 _
  have hcI : c.im = 0 := fubiniStudyTopTrace_rational_real W 0 v
  have ha : (a.re : ℂ) = a := Complex.ext (by simp) (by simp [haI])
  have hc : (c.re : ℂ) = c := Complex.ext (by simp) (by simp [hcI])
  have ha₀ : a.re ≠ 0 := fun h => hA (ha.symm.trans (by simp [h]))
  have hc₀ : c.re ≠ 0 := fun h => hC (hc.symm.trans (by simp [h]))
  refine ⟨a.re / c.re, div_ne_zero ha₀ hc₀, fun y => ?_⟩
  have hScale : ((a.re / c.re : ℝ) : ℂ) * c = a := by
    rw [Complex.ofReal_div, ha, hc, div_mul_cancel₀ _ hC]
  obtain ⟨z, rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hX).mp (complexH2_finrank W hW) y
  change fubiniStudyTopTrace V 0 (f (z • x)) = ((a.re / c.re : ℝ) : ℂ) * fubiniStudyTopTrace W 0 (z • x)
  simp only [map_smul, smul_eq_mul]
  change z * a = ((a.re / c.re : ℝ) : ℂ) * (z * c)
  rw [mul_left_comm, hScale]

#print axioms compare_curveTopTraces

end

end MumfordUpstream.CurveTopTraceTransport
