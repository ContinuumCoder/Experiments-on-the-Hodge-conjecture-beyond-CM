import MumfordUpstream.CubicSphereBoxAxisBetti
import MumfordUpstream.CubicSphereBoxPermuteCube
import MumfordUpstream.CubicWitnessAxisPermutation

/-! A closed Betti test cube for any chosen axis of either original
witness equation, taken in coordinates that put that axis first. -/

namespace MumfordUpstream.CubicAnalyticJets

open Complex Metric Polynomial Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration MumfordUpstream.CubicWeightedPoleChart
open MumfordUpstream.CubicFacetPoleResidues MumfordUpstream.CubicCubeBettiDetection
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open OAI.AlgebraicTopology.DeRham.Comparison.StokesF.SingularCubeStokes
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 4400000
attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

/-- A closed smooth test period of the double cover with equation
`z² + φ(q) + δ = 0`, away from its branch points and the points above zero. -/
def HasQuarticAxisPeriod (δ : ℂ) (φ : ℂ[X]) : Prop :=
  ∃ q z : ℝ → ℂ, Function.Periodic q 1 ∧ Function.Periodic z 1 ∧
    ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ z ∧
    (∀ t : ℝ, (z t)^2 + φ.eval (q t) + δ = 0 ∧ q t ≠ 0 ∧ z t ≠ 0) ∧
    (∫ t in (0 : ℝ)..1, deriv q t / z t) ≠ 0

private theorem quarticAxis_exists_smooth_root (δ : ℂ) (φ ψ : ℂ[X])
    (hψ : ψ.eval 0 = 0) (hPeriod : HasQuarticAxisPeriod δ φ) :
    ∃ (q z : ℝ → ℂ) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ q ∧ Function.Periodic q 1 ∧
      Function.Periodic z 1 ∧ (∀ t, q t ≠ 0 ∧ z t ≠ 0) ∧
      (∀ t, (z t)^2 + φ.eval (q t) + δ = 0) ∧
      let u := axisTransverseRoot z ψ
      (∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
        ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (t,p)) ∧
      (∀ t, u t (0,0) = z t ∧ AnalyticOnNhd ℂ (u t) (ball 0 R ×ˢ ball 0 R) ∧
        ∀ p ∈ ball 0 R ×ˢ ball 0 R, (u t p)^2 = (z t)^2 + p.2 - ψ.eval p.1 ∧ u t p ≠ 0) ∧
      (∫ t in (0 : ℝ)..1, deriv q t / z t) ≠ 0 := by
  obtain ⟨q,z,hQp,hZp,hQ,hZ,hE,hNZ⟩ := hPeriod
  obtain ⟨R,hR,hC,hU⟩ := exists_axisTransverseRoot_smooth z ψ hψ hZ hZp
    (fun t => (hE t).2.2)
  exact ⟨q,z,R,hR,hQ,hQp,hZp,fun t => (hE t).2,fun t => (hE t).1,hC,hU,hNZ⟩

/-- The chosen first-axis jet is detected by integrating the actual
normalized pole over a closed smooth cube. -/
theorem compactFace_axisJet_cube (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (hTests : QuarticFaceTests δ f) (hPeriod : HasQuarticAxisPeriod δ (f .q))
    (F N : MvPolynomial NewtonVariable ℂ)
    (hF : ∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hInitial : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F =
      compactInitialFace κ δ f (fun i => (firstCompactFacetWeight i : ℝ)) 4)
    (hN : N.coeff 0 = 0) (hNt : N.coeff (Finsupp.single .t 1) = 0)
    (hNq : N.coeff (Finsupp.single .q 1) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : SmoothManifoldCube (Fin 5 → ℂ) (sphereBoxDeletedBall F ε) 5,
      (∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
        (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
         IsDegenerateManifoldCube (manifoldCubeFace σ i 0))) ∧
      manifoldCubeIntegration σ (sphereBoxDoublePoleSmoothCocycle F N ε).val ≠ 0 := by
  let φ := f .q
  let ψ := f .r
  have hψ : ψ.eval 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (hTests.const .r)
  obtain ⟨q,z,R,hR,hQ,hQp,hZp,hNZ,hZEq,hC,hU,hNonzero⟩ :=
    quarticAxis_exists_smooth_root δ φ ψ hψ hPeriod
  let u := axisTransverseRoot z ψ
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  have hUp : Function.Periodic u 1 := axisTransverseRoot_periodic z ψ hZp
  have hq (t : ℝ) : q t ≠ 0 := (hNZ t).1
  have hz (t : ℝ) : z t ≠ 0 := (hNZ t).2
  have hEq (t : ℝ) (p : ℂ × ℂ) (hp : p ∈ ball 0 R ×ˢ ball 0 R) :
      (u t p)^2 = p.2 - φ.eval (q t) - ψ.eval p.1 - δ ∧ u t p ≠ 0 := by
    have he := (hU t).2.2 p hp
    have he' : (u t p)^2 = (z t)^2 + p.2 - ψ.eval p.1 := he.1
    refine ⟨?_,he.2⟩
    rw [he']
    linear_combination hZEq t
  obtain ⟨η,hη,hDisk⟩ := axisSphere_exists_radial_safe κ δ f hTests hκ hρ hρR
    q hQ hQp hq u hUp hC (fun t p hp => (hEq t p hp).1) F hF hInitial ε hε
  have hSafe (x : Fin 5 → ℝ) : axisSphereRaw κ η ρ q u x ∈ ball 0 ε ∧
      MvPolynomial.eval (axisSphereRaw κ η ρ q u x) F ≠ 0 := by
    have hV : sphereBoxCircle ρ (x 2) ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ.le _
    have hs : sphereBoxCircle η (x 0) ∈ sphere (0 : ℂ) η := circleMap_mem_sphere 0 hη.le _
    have hs₀ : sphereBoxCircle η (x 0) ≠ 0 := by
      simp [sphereBoxCircle,circleMap_eq_center_iff,hη.ne']
    exact hDisk (x 1) _ hV _ (sphereBoxPole_mem_facetSphere _ _) _ (sphere_subset_closedBall hs) hs₀
  let b := N.coeff (Finsupp.single .q 1)
  let c := N.coeff (Finsupp.single .r 1)
  have hFaceN : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N =
        MvPolynomial.C b * MvPolynomial.X .q + MvPolynomial.C c * MvPolynomial.X .r := by
    simpa [b,c,hNt] using firstFacet_weightOne_component N
  have hCoeff := axisSpherePole_iteratedPeriod F N κ b c hκ hη hρ hρR q z hq hz u ψ
    (fun t => (hU t).2.1) (fun t => (hU t).1) (fun t p hp => ((hU t).2.2 p hp).1)
    hF (firstFacet_support_minOne_of_const_eq_zero N hN) hFaceN
    (fun t v hv w hw => axisSpherePoint_initial κ δ f hTests hκ hρ hρR
      q hq u (fun t p hp => (hEq t p hp).1) t v hv w hw F hInitial)
    (fun t v hv w hw s hs hs₀ => (hDisk t v hv w hw s hs hs₀).2)
  have hsmooth := axisSphereRaw_contDiff κ hκ (η := η) hρ hρR q u hQ hq hC
  let σ := axisSphereCube F ε κ q u hsmooth hSafe
  have hQ₁ : q 1 = q 0 := by simpa only [zero_add] using hQp 0
  have hU₁ : u 1 = u 0 := by simpa only [zero_add] using hUp 0
  have hFaces := axisSphereCube_faces F ε κ q u hQ₁ hU₁ hsmooth hSafe
  have hI := axisSphereCube_integral_eq_period F N ε κ δ φ ψ hκ hρ hρR q hQ hq u hC hEq hSafe
  have hCont := axisSpherePoleCoefficient_continuous F N κ hκ hρ hρR q hQ hq u hC (fun x => (hSafe x).2)
  dsimp only at hI
  rw [unitBoxIntegral_nestedSphereRadial _ hCont,hCoeff] at hI
  have hSpeed : boxCircleSpeed ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  exact ⟨σ,hFaces,hI.trans_ne (mul_ne_zero hSpeed (mul_ne_zero (by norm_num) (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hSpeed) (div_ne_zero hNq (mul_ne_zero hκ two_ne_zero))) hNonzero)))⟩

/-- A test in permuted coordinates yields a nonzero Betti class for the
polynomial in its original corrected coordinates. -/
theorem normalized_axisJet_betti_ne_zero (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (a : NewtonAxis)
    (hκ : κ ≠ 0) (hTests : QuarticFaceTests δ f) (hPeriod : HasQuarticAxisPeriod δ (f a))
    (G N : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (hN : N.coeff 0 = 0) (hNt : N.coeff (Finsupp.single .t 1) = 0)
    (hNa : N.coeff (Finsupp.single a.coordinate 1) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    let F := normalizedLocalPolynomial κ δ f + G
    sphereBoxDoublePoleBettiClass F N ε ≠ 0 := by
  let F := normalizedLocalPolynomial κ δ f + G
  let π := witnessNewtonPerm a
  let G' := MvPolynomial.rename π G
  let N' := MvPolynomial.rename π N
  have hEq : MvPolynomial.rename π F =
      normalizedLocalPolynomial κ δ (f ∘ witnessAxisPerm a) + G' := by
    rw [show F = normalizedLocalPolynomial κ δ f + G from rfl,map_add]
    rw [rename_witness_normalized]
  obtain ⟨hMin,hInitial⟩ := firstFacet_minAndInitial κ δ (f ∘ witnessAxisPerm a) G'
    (rename_witness_high_order a G hG)
  rw [← hEq] at hMin hInitial
  have h0 : N'.coeff 0 = 0 := (rename_witness_coeff_zero a N).trans hN
  have ht : N'.coeff (Finsupp.single .t 1) = 0 := (rename_witness_coeff_t a N).trans hNt
  have ha : N'.coeff (Finsupp.single .q 1) ≠ 0 := (rename_witness_coeff_q a N).trans_ne hNa
  have hP : HasQuarticAxisPeriod δ ((f ∘ witnessAxisPerm a) .q) := by
    simpa only [Function.comp_apply,witnessAxisPerm_q] using hPeriod
  obtain ⟨σ,hFaces,hI⟩ := compactFace_axisJet_cube κ δ (f ∘ witnessAxisPerm a) hκ
    (witnessQuarticTests_perm hTests a) hP (MvPolynomial.rename π F) N' hMin hInitial h0 ht ha ε hε
  exact sphereBox_betti_ne_zero_of_renamed_cube π F N ε hε σ hFaces hI

theorem witnessFace_axisJet_cube (j : Fin 2) (a : NewtonAxis) (F N : MvPolynomial NewtonVariable ℂ)
    (hF : ∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hInitial : let H := checkedFaceCoefficients ℂ
      MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F =
        compactInitialFace (H.cubic j) (H.constant j) (H.quartic j ∘ witnessAxisPerm a)
          (fun i => (firstCompactFacetWeight i : ℝ)) 4)
    (hN : N.coeff 0 = 0) (hNt : N.coeff (Finsupp.single .t 1) = 0)
    (hNq : N.coeff (Finsupp.single .q 1) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : SmoothManifoldCube (Fin 5 → ℂ) (sphereBoxDeletedBall F ε) 5,
      (∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
        (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
         IsDegenerateManifoldCube (manifoldCubeFace σ i 0))) ∧
      manifoldCubeIntegration σ (sphereBoxDoublePoleSmoothCocycle F N ε).val ≠ 0 := by
  let H := checkedFaceCoefficients ℂ
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  have hP : HasQuarticAxisPeriod (H.constant j) (H.quartic j a) :=
    witnessAxis_exists_smooth_closed_period j a
  apply compactFace_axisJet_cube (H.cubic j) (H.constant j) (H.quartic j ∘ witnessAxisPerm a) hκ
    (witnessQuarticTests_perm hTests a) _ F N hF hInitial hN hNt hNq ε hε
  simpa only [Function.comp_apply,witnessAxisPerm_q] using hP

theorem normalizedWitness_axisJet_betti_ne_zero (j : Fin 2) (a : NewtonAxis)
    (G N : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (hN : N.coeff 0 = 0) (hNt : N.coeff (Finsupp.single .t 1) = 0)
    (hNa : N.coeff (Finsupp.single a.coordinate 1) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    let H := checkedFaceCoefficients ℂ
    let F := normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G
    sphereBoxDoublePoleBettiClass F N ε ≠ 0 := by
  let H := checkedFaceCoefficients ℂ
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  exact normalized_axisJet_betti_ne_zero (H.cubic j) (H.constant j) (H.quartic j) a hκ hTests
    (witnessAxis_exists_smooth_closed_period j a) G N hG hN hNt hNa ε hε

#print axioms compactFace_axisJet_cube
#print axioms normalized_axisJet_betti_ne_zero
#print axioms witnessFace_axisJet_cube
#print axioms normalizedWitness_axisJet_betti_ne_zero

end
end MumfordUpstream.CubicAnalyticJets
