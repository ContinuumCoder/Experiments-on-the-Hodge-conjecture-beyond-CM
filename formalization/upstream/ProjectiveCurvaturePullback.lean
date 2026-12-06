import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveGluing
import OAI.Analysis.DifferentialForms.Manifold.PullbackLaws

/-! Functoriality of projective curvature for compatible homogeneous
coordinate maps, proved on the open domains of the local lifts. -/

namespace MumfordUpstream.ProjectiveCurvaturePullback

open Set TopologicalSpace
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveGluing.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ManifoldMetric.CM.Construction
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Geometry.ComplexTorus.RiemannProjectivity.ProjectivityCriterion.Construction
open scoped Manifold ContDiff

attribute [local instance] OAI.Analysis.DifferentialForms.Manifold.ComplexCharts.complexManifold_isRealSmooth

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]
  {ι : Type} [fι : Fintype ι]

private theorem localLiftCurvature_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (U : Set N) (hU : IsOpen U)
    (a : N → ι → ℂ) (ha : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,ι → ℂ) ∞ a U)
    (ha₀ : ∀ y ∈ U, a y ≠ 0) (x : M) (hx : g x ∈ U) :
    (manifoldLiftCurvature (E := F) a).pullback (E := E) g x =
      manifoldLiftCurvature (E := E) (a ∘ g) x := by
  let V := g ⁻¹' U
  have hV : IsOpen V := hU.preimage hg.continuous
  have hSmooth := manifoldLiftBerry_smooth (E := F) hU a ha ha₀
  have hb (y : M) (hy : y ∈ V) : manifoldLiftBerry (E := E) (a ∘ g) y =
      (manifoldLiftBerry (E := F) a).pullback (E := E) g y := by
    have hA := ((manifoldLift_realSmooth hU a ha (g y) hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hComp := mfderiv_comp (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F)) (I'' := 𝓘(ℝ,ι → ℂ))
      y hA (hg.mdifferentiableAt (by simp))
    simp only [manifoldLiftBerry, Algebra.RawManifoldForm.pullback_apply, hComp, Function.comp_apply]
    ext v
    rfl
  change (manifoldLiftBerry (E := F) a).exteriorDerivative.pullback (E := E) g x =
    (manifoldLiftBerry (E := E) (a ∘ g)).exteriorDerivative x
  calc
    _ = ((manifoldLiftBerry (E := F) a).pullback (E := E) g).exteriorDerivative x :=
      ((manifoldLiftBerry (E := F) a).exteriorDerivative_pullback_on hV hU hSmooth
        g hg.contMDiffOn (fun _ h => h) hx).symm
    _ = _ := Algebra.RawManifoldForm.exteriorDerivative_congr_on _ _ hV (fun y hy => (hb y hy).symm) hx

/-- Pulling back the global projective curvature agrees with constructing
it on the source from the pulled-back projective coordinate map. -/
theorem projectiveCurvatureForm_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g)
    (p : N → Projectivization ℂ (ι → ℂ)) (hp : Continuous p)
    (hN : ∀ i, ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,ι → ℂ) ∞
      (projectivePullbackChart p i) (projectiveLiftDomain p hp i : Set N))
    (q : M → Projectivization ℂ (ι → ℂ)) (hq : Continuous q)
    (hM : ∀ i, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ι → ℂ) ∞
      (projectivePullbackChart q i) (projectiveLiftDomain q hq i : Set M))
    (h : q = p ∘ g) :
    (projectiveCurvatureForm p hp hN).val.pullback g = (projectiveCurvatureForm q hq hM).val := by
  subst q
  funext x
  obtain ⟨i,hi⟩ := projectiveLift_cover p hp (g x)
  have hi' : x ∈ projectiveLiftDomain (p ∘ g) hq i := hi
  change (projectiveCurvatureRaw p hp).pullback g x = projectiveCurvatureRaw (p ∘ g) hq x
  rw [Algebra.RawManifoldForm.pullback_apply, projectiveCurvatureRaw_eq p hp hN i hi,
    projectiveCurvatureRaw_eq (p ∘ g) hq hM i hi']
  exact localLiftCurvature_pullback g hg _ (projectiveLiftDomain p hp i).isOpen
    _ (hN i) (fun y hy => projectiveLift_nonzero p hp i y hy) x hi

#print axioms projectiveCurvatureForm_pullback

/-- The same assertion with a transported equality of the coordinate
index types of the two projective embeddings. -/
theorem projectiveCurvatureForm_pullback_of_indices (g : M → N)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g)
    {κ : Type} [fκ : Fintype κ] (hι : κ = ι)
    (p : N → Projectivization ℂ (ι → ℂ)) (hp : Continuous p)
    (hN : ∀ i, ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,ι → ℂ) ∞
      (projectivePullbackChart p i) (projectiveLiftDomain p hp i : Set N))
    (q : M → Projectivization ℂ (κ → ℂ)) (hq : Continuous q)
    (hM : ∀ i, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,κ → ℂ) ∞
      (projectivePullbackChart q i) (projectiveLiftDomain q hq i : Set M))
    (h : (hι ▸ q : M → Projectivization ℂ (ι → ℂ)) = p ∘ g) :
    (projectiveCurvatureForm p hp hN).val.pullback g = (projectiveCurvatureForm q hq hM).val := by
  subst κ
  have hF : fκ = fι := Subsingleton.elim _ _
  subst fκ
  exact projectiveCurvatureForm_pullback g hg p hp hN q hq hM h

#print axioms projectiveCurvatureForm_pullback_of_indices

end
end MumfordUpstream.ProjectiveCurvaturePullback
