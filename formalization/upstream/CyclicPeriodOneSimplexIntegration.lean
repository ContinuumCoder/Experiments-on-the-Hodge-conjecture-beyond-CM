import Mumford.CyclicPeriodPathPotential
import OAI.AlgebraicTopology.DeRham.Comparison.SmoothSimplexAugmentation
import OAI.AlgebraicTopology.DeRham.Comparison.SmoothSimplexStokes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! In degree one the pinned de Rham comparison uses the same
interval integral as the cyclic curve, after the Duffy orientation sign. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set MeasureTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped Manifold ContDiff Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem integral_unit_cube_one (f : (Fin 1 → ℝ) → ℂ) :
    (∫ x in Icc (fun _ : Fin 1 => (0:ℝ)) (fun _ => 1), f x) =
      ∫ t in (0:ℝ)..1, f (fun _ => t) := by
  have h := (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) f
    (Icc (fun _ : Fin 1 => (0:ℝ)) (fun _ => 1))).symm
  have hset : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
      Icc (fun _ : Fin 1 => (0:ℝ)) (fun _ => 1) = Icc (0:ℝ) 1 :=
    (OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc _ _
  rw [hset] at h
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  exact h

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Actual degree-one smooth-singular integration is minus the
ordinary interval integral in the Duffy cube parameter. -/
theorem smoothSimplexIntegration_one_eq_interval
    (s : (OAI.AlgebraicTopology.Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex E M).toSSet _⦋1⦌)
    (α : OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm E M 1) :
    SmoothSimplexIntegration.smoothSimplexIntegration s α =
      -(∫ t in (0:ℝ)..1,
        ManifoldCubeIntegration.manifoldCubePullback (ManifoldSimplexCube.manifoldSimplexCube s) α
          (fun _ => t) (fun j => Pi.single j 1)) := by
  rw [SmoothSimplexIntegration.smoothSimplexIntegration_eq_integral,integral_unit_cube_one,pow_one,neg_one_smul]

/-- A smooth simplex and the covering path give the same integral if their
pulled-back coefficients agree in the interior with the Duffy orientation. -/
theorem smoothSimplexIntegration_eq_coverIntervalIntegral_of_Ioo {b : CoverType} {p : IncidenceIndex → ℂ}
    (P : CoverIntervalPath b p) (q : ℂ → ℂ)
    (s : (OAI.AlgebraicTopology.Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex E M).toSSet _⦋1⦌)
    (α : OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm E M 1)
    (hCoeff : ∀ t ∈ Ioo (0:ℝ) 1,
      ManifoldCubeIntegration.manifoldCubePullback (ManifoldSimplexCube.manifoldSimplexCube s) α
        (fun _ => t) (fun j => Pi.single j 1) =
        -(deriv P.base (1-t)*(q (P.base (1-t))/P.lift (1-t)))) :
    SmoothSimplexIntegration.smoothSimplexIntegration s α = P.integral q := by
  let f (t : ℝ) := deriv P.base t*(q (P.base t)/P.lift t)
  have h : (∫ t in (0:ℝ)..1,
      ManifoldCubeIntegration.manifoldCubePullback (ManifoldSimplexCube.manifoldSimplexCube s) α
        (fun _ => t) (fun j => Pi.single j 1)) = ∫ t in (0:ℝ)..1, -(f (1-t)) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one hCoeff
  rw [smoothSimplexIntegration_one_eq_interval,h,intervalIntegral.integral_neg,neg_neg]
  have he := intervalIntegral.integral_comp_sub_left f (a := (0:ℝ)) (b := 1) 1
  simpa only [sub_self,sub_zero,CoverIntervalPath.integral,f] using he

/-- For a smooth simplex whose pulled-back coefficient is the reversed
coefficient of the covering path, the two actual integrals coincide. -/
theorem smoothSimplexIntegration_eq_coverIntervalIntegral {b : CoverType} {p : IncidenceIndex → ℂ}
    (P : CoverIntervalPath b p) (q : ℂ → ℂ)
    (s : (OAI.AlgebraicTopology.Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex E M).toSSet _⦋1⦌)
    (α : OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm E M 1)
    (hCoeff : ∀ t ∈ uIcc (0:ℝ) 1,
      ManifoldCubeIntegration.manifoldCubePullback (ManifoldSimplexCube.manifoldSimplexCube s) α
        (fun _ => t) (fun j => Pi.single j 1) =
        -(deriv P.base (1-t)*(q (P.base (1-t))/P.lift (1-t)))) :
    SmoothSimplexIntegration.smoothSimplexIntegration s α = P.integral q := by
  apply smoothSimplexIntegration_eq_coverIntervalIntegral_of_Ioo P q s α
  intro t ht
  apply hCoeff
  rw [uIcc_of_le zero_le_one]
  exact ⟨ht.1.le, ht.2.le⟩

/-- The native smooth-singular integration cochain evaluates an exact
one-form by the two genuine endpoints of its smooth simplex. -/
theorem smoothSimplexIntegration_exact_one
    (s : (OAI.AlgebraicTopology.Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex E M).toSSet _⦋1⦌)
    (g : OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm E M 0) :
    SmoothSimplexIntegration.smoothSimplexIntegration s g.d =
      g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of M)).δ 0 s.val)) 0 -
        g (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of M)).δ 1 s.val)) 0 := by
  rw [SmoothSimplexStokes.smoothSimplexStokes,Fin.sum_univ_two]
  simp only [SmoothSimplexAugmentation.smoothSimplexIntegration_zero,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,one_zsmul,neg_one_zsmul,sub_eq_add_neg]
  rfl

#print axioms smoothSimplexIntegration_one_eq_interval
#print axioms smoothSimplexIntegration_eq_coverIntervalIntegral_of_Ioo
#print axioms smoothSimplexIntegration_eq_coverIntervalIntegral
#print axioms smoothSimplexIntegration_exact_one

end

end MumfordUpstream.CyclicPeriodCompactCurve
