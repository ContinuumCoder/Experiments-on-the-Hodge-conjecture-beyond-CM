import MumfordUpstream.CubicAnalyticPoleVolumeFrame
import MumfordUpstream.CubicAnalyticPoleLocalFrame
import MumfordUpstream.ComplexCovectorType
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.ScalarCoefficients

/-! # Volume-dual vectors of the genuine pole numerators -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicGeometry.Comparison.Betti
open CubicAnalyticPoleVolumeFrame
open scoped ContDiff

noncomputable section

private abbrev FourForms (U : Opens AmbientModel) :=
  Holomorphic.DeRhamComplex.forms AmbientModel U 4

private abbrev coefficients (U : Opens AmbientModel) (a : FourForms U) :=
  Holomorphic.CoefficientMem.formToHolomorphicCoefficients U 4 a

private def volumeDualValue (e : Module.Basis (Fin 5) ℂ AmbientModel) (u : Basic.FormValue AmbientModel 4) :
    AmbientModel :=
  e.equivFun.symm (fun j => (-1 : ℂ) ^ j.val * u (fun q => e (j.succAbove q)))

private theorem volumeDualValue_eq (e : Module.Basis (Fin 5) ℂ AmbientModel)
    (u : Basic.FormValue AmbientModel 4) (a : AmbientModel [⋀^Fin 4]→ₗ[ℂ] ℂ)
    (ha : ∀ v, a v = u v) :
    volumeDualValue e u = (volumeContraction e).symm a := by
  apply e.equivFun.injective
  rw [volumeDualValue, LinearEquiv.apply_symm_apply]
  funext j
  change (-1 : ℂ) ^ j.val * u (fun q => e (j.succAbove q)) =
    e.repr ((volumeContraction e).symm a) j
  have hs : (-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val = 1 := by fin_cases j <;> norm_num
  rw [← ha, volumeContraction_coordinate, ← mul_assoc, hs, one_mul]

/-- The vector obtained by contracting the standard affine volume with the
native holomorphic four-form numerator. -/
def volumeDualSection (e : Module.Basis (Fin 5) ℂ AmbientModel) (U : Opens AmbientModel)
    (a : FourForms U) : Holomorphic.CoefficientMem.holomorphicSections U AmbientModel :=
  ⟨fun x => volumeDualValue e ((coefficients U a).val x), by
    let v := OpenD.openFormExtension U (coefficients U a).val
    have hv : ContDiffOn ℂ ∞ v U := (coefficients U a).property.2
    let f (j : Fin 5) := Holomorphic.ScalarCoefficients.complexCovectorEvaluation
      (fun q => e (j.succAbove q))
    have hPi : ContDiffOn ℂ ∞ (fun x => fun j => (-1 : ℂ) ^ j.val * f j (v x)) U := by
      apply contDiffOn_pi.mpr
      intro j
      exact contDiffOn_const.mul ((f j).contDiff.comp_contDiffOn hv)
    have h := e.equivFunL.symm.contDiff.comp_contDiffOn hPi
    apply h.congr
    intro x hx
    let y : U := ⟨x, hx⟩
    rw [Holomorphic.CoefficientMem.openCoefficientExtension_apply U _ y]
    change volumeDualValue e ((coefficients U a).val y) =
      e.equivFun.symm (fun j => (-1 : ℂ) ^ j.val * v x (fun q => e (j.succAbove q)))
    rw [show v x = (coefficients U a).val y from OpenD.openFormExtension_apply U _ y]
    rfl⟩

theorem volumeDualSection_evaluation (e : Module.Basis (Fin 5) ℂ AmbientModel) (U : Opens AmbientModel)
    (a : FourForms U) (x : U) (t : Fin 4 → AmbientModel) :
    (coefficients U a).val x t = e.det (Fin.cons ((volumeDualSection e U a).val x) t) := by
  let u := (coefficients U a).val x
  obtain ⟨c, hc⟩ := MumfordUpstream.ComplexCovectorType.exists_complexAlternating_of_pure u
    ((coefficients U a).property.1 x)
  change u t = e.det (Fin.cons (volumeDualValue e u) t)
  rw [← hc, volumeDualValue_eq e u c hc, ← volumeContraction_apply, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 1500000 in
theorem volumeDualSection_restrict (e : Module.Basis (Fin 5) ℂ AmbientModel)
    {V U : Opens AmbientModel} (h : V ≤ U) (a : FourForms U) :
    volumeDualSection e V (holomorphicOpenRestriction h 4 a) =
      Holomorphic.Restrictions.holomorphicSectionRestrict h (volumeDualSection e U a) := by
  apply Subtype.ext
  funext x
  change volumeDualValue e ((coefficients V (holomorphicOpenRestriction h 4 a)).val x) =
    volumeDualValue e ((coefficients U a).val (Opens.inclusion h x))
  have hcoeff : coefficients V (holomorphicOpenRestriction h 4 a) =
      Holomorphic.CoefficientRestriction.holomorphicCoefficientRestrict h (coefficients U a) :=
    Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback h a
  rw [hcoeff]
  rfl

/-- The same pointwise volume-change formula applies to the actual
holomorphic numerator covectors on two cubic affine charts. -/
theorem volumeDualSection_change (e f : Module.Basis (Fin 5) ℂ AmbientModel) (U V : Opens AmbientModel)
    (a : FourForms U) (b : FourForms V) (x : U) (y : V)
    (T : AmbientModel ≃ₗ[ℂ] AmbientModel) (c : ℂ)
    (h : ∀ t : Fin 4 → AmbientModel,
      (coefficients V b).val y (fun j => T (t j)) = c * (coefficients U a).val x t)
    (hdet : f.det (fun j => T (e j)) ≠ 0) :
    (volumeDualSection f V b).val y =
      (c / f.det (fun j => T (e j))) • T ((volumeDualSection e U a).val x) := by
  let u := (coefficients U a).val x
  let v := (coefficients V b).val y
  obtain ⟨A, hA⟩ := MumfordUpstream.ComplexCovectorType.exists_complexAlternating_of_pure u
    ((coefficients U a).property.1 x)
  obtain ⟨B, hB⟩ := MumfordUpstream.ComplexCovectorType.exists_complexAlternating_of_pure v
    ((coefficients V b).property.1 y)
  have h' : B.compLinearMap T.toLinearMap = c • A := by
    apply AlternatingMap.ext
    intro w
    change B (fun j => T (w j)) = c * A w
    rw [hA, hB]
    exact h w
  change volumeDualValue f v = (c / f.det (fun j => T (e j))) • T (volumeDualValue e u)
  rw [volumeDualValue_eq e u A hA, volumeDualValue_eq f v B hB]
  exact volumeContraction_pullback e f T A B c h' hdet

#print axioms volumeDualSection
#print axioms volumeDualSection_evaluation
#print axioms volumeDualSection_change

end

end MumfordUpstream.CubicAmbientTopology
