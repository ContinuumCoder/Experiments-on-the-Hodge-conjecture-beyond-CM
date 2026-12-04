import MumfordUpstream.CubicSphereBoxParameters
import MumfordUpstream.CubicCubeBettiDetection

/-! Actual smooth cubes in the original finite chart, with the sphere
parametrized by latitude and longitude. Both latitude faces are
degenerate in the sense required by the manifold Stokes theorem. -/

namespace MumfordUpstream.CubicAnalyticJets

open Complex Metric MvPolynomial Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicFacetPoleResidues MumfordUpstream.CubicWeightedPoleChart
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 1200000

private abbrev Box := Fin 5 → ℝ

private theorem angularProjection_contDiff (i : Fin 5) :
    ContDiff ℝ ∞ (fun x : Box => x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff

private theorem panelCircle_contDiff (ρ : ℝ) (i : Fin 5) :
    ContDiff ℝ ∞ (fun x : Box => sphereBoxCircle ρ (x i)) :=
  (sphereBoxCircle_contDiff ρ).comp (angularProjection_contDiff i)

private theorem boxProjection_contDiff :
    ContDiff ℝ ∞ (fun x : Box => (sphereBoxPole (x 3) (x 4)).fst) := by
  have hA : ContDiff ℝ ∞ (fun x : Box => Real.pi * x 3) :=
    contDiff_const.mul (angularProjection_contDiff 3)
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hA)).mul
    (panelCircle_contDiff 1 4)

/-- The explicit weighted radial parametrization of the five-box. -/
def sphereBoxRadialRaw (κ : ℂ) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (u : ℂ × ℂ × ℂ → ℂ) (x : Box) : NewtonVariable → ℂ :=
  fun i => (sphereBoxParameters hη hρ x).1.val ^ firstCompactFacetWeight i *
    facetSphereWeightedCoordinates κ ρ u (sphereBoxParameters hη hρ x).2 i

theorem sphereBoxRadialRaw_contDiff (κ : ℂ) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hU : AnalyticOnNhd ℂ u (facetRootDomain R)) :
    ContDiff ℝ ∞ (sphereBoxRadialRaw κ hη hρ u) := by
  let Q (x : Box) := sphereBoxCircle ρ (x 1)
  let V (x : Box) := sphereBoxCircle ρ (x 2)
  let W (x : Box) := (sphereBoxPole (x 3) (x 4)).1
  let S (x : Box) : ℂ := (sphereBoxPole (x 3) (x 4)).2
  let Y (x : Box) : ℂ × ℂ × ℂ := (Q x, (ρ : ℂ) * W x, V x)
  have hQ : ContDiff ℝ ∞ Q := panelCircle_contDiff ρ 1
  have hV : ContDiff ℝ ∞ V := panelCircle_contDiff ρ 2
  have hW : ContDiff ℝ ∞ W := boxProjection_contDiff
  have hS : ContDiff ℝ ∞ S :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
      (contDiff_const.mul (angularProjection_contDiff 3)))
  have hY : ContDiff ℝ ∞ Y := hQ.prodMk ((contDiff_const.mul hW).prodMk hV)
  have hNorm (t : ℝ) : ‖sphereBoxCircle ρ t‖ = ρ := by
    rw [sphereBoxCircle, norm_circleMap_zero, abs_of_pos hρ]
  have hDom (x : Box) : Y x ∈ facetRootDomain R := by
    have hW' := sphereBoxPole_mem_facetSphere (x 3) (x 4)
    change ‖W x‖ ^ 2 + ((sphereBoxPole (x 3) (x 4)).2)^2 = 1 at hW'
    have hLW : ‖W x‖ ≤ 1 := by
      nlinarith [sq_nonneg ((sphereBoxPole (x 3) (x 4)).2), norm_nonneg (W x)]
    have hLR : ‖(ρ : ℂ) * W x‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le hLW
    refine ⟨mem_ball_zero_iff.mpr ?_, mem_ball_zero_iff.mpr (hLR.trans_lt hρR),
      mem_ball_zero_iff.mpr ?_⟩
    · exact (hNorm (x 1)).trans_lt hρR
    · exact (hNorm (x 2)).trans_lt hρR
  let U := u ∘ Y
  have hUS : ContDiff ℝ ∞ U := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact ((hU (Y x) (hDom x)).contDiffAt.restrict_scalars ℝ).comp x hY.contDiffAt
  have hP : ContDiff ℝ ∞ (fun x : Box => star (W x) * (U x)^2 / (κ * Q x * (ρ : ℂ))) := by
    have hStar : ContDiff ℝ ∞ (fun x : Box => star (W x)) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp hW
    have hNum : ContDiff ℝ ∞ (fun x : Box => star (W x) * (U x)^2) :=
      hStar.mul (hUS.pow 2)
    have hDen : ContDiff ℝ ∞ (fun x : Box => κ * Q x * (ρ : ℂ)) :=
      (contDiff_const.mul hQ).mul contDiff_const
    simp only [div_eq_mul_inv]
    refine hNum.mul (hDen.inv ?_)
    intro x
    have hq : Q x ≠ 0 := by
      intro h
      have hh := hNorm (x 1)
      change ‖Q x‖ = ρ at hh
      rw [h,norm_zero] at hh
      exact (ne_of_gt hρ) hh.symm
    exact mul_ne_zero (mul_ne_zero hκ hq) (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ))
  have hA : ContDiff ℝ ∞ (fun x : Box => sphereBoxCircle η (x 0)) := panelCircle_contDiff η 0
  apply contDiff_pi.mpr
  intro i
  have hi := hA.pow (firstCompactFacetWeight i)
  cases i
  · exact hi.mul (hS.mul hUS)
  · exact hi.mul contDiff_const
  · exact hi.mul hP
  · exact hi.mul hQ
  · exact hi.mul (contDiff_const.mul hW)

private theorem continuous_fin5_polynomialEvaluation (F : MvPolynomial (Fin 5) ℂ) :
    Continuous (fun x : Coordinates 5 => eval x F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (continuous_const : Continuous (fun _ : Coordinates 5 => c))
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | mul_X f i hf => simpa only [map_mul, eval_X, Pi.mul_def] using hf.mul (continuous_apply i)

/-- The deleted finite chart in a ball about one of the translated points. -/
def unframedMovingBallComplement (P : PlaneRows ℂ) (lam : ℂ) (j : Fin 2) (ε : ℝ) :
    Opens (Coordinates 5) :=
  ⟨{v | v ∈ ball 0 ε ∧ eval v (unframedMovingEquation P lam j) ≠ 0},
    isOpen_ball.inter ((isOpen_ne (x := (0 : ℂ))).preimage (continuous_fin5_polynomialEvaluation _))⟩

/-- The explicitly lifted tube is a smooth cube in the original chart,
with its boundary meeting Stokes' cancellation and degeneracy criteria. -/
theorem unframedMoving_exists_sphereBox
    (P : PlaneRows ℂ) (lam : ℂ)
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen)
    (j : Fin 2) :
    let H := configurationNewtonAtPoint P lam h₀ h₁ hA hdet
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∃ (u : ℂ × ℂ × ℂ → ℂ) (R ρ : ℝ) (hρ : 0 < ρ), ρ < R ∧
        AnalyticOnNhd ℂ u (facetRootDomain R) ∧
        (∀ x ∈ facetRootDomain R,
          (u x)^2 = x.2.2 - (H.quartic j .q).eval x.1 - (H.quartic j .r).eval x.2.1 -
            H.constant j ∧ u x ≠ 0) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ (η : ℝ) (hη : 0 < η), η < B →
          ∃ σ : SmoothManifoldCube (Coordinates 5) (unframedMovingBallComplement P lam j ε) 5,
          (∀ x, (σ x).val = movingSphereTubeChart P lam h₀ h₁ hA hdet j D
             (sphereBoxRadialRaw (H.cubic j) hη hρ u x)) ∧
          ∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
            (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
             IsDegenerateManifoldCube (manifoldCubeFace σ i 0)) := by
  let H := configurationNewtonAtPoint P lam h₀ h₁ hA hdet
  have hCertificate : H.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp hOpen
  have hκ : H.cubic j ≠ 0 :=
    (H.quarticFaceTests_of_certificate_ne_zero hCertificate j).1
  obtain ⟨D,h₃,hD,u,R,ρ,hρ,hρR,hu,hE,hLift⟩ :=
    unframedMoving_exists_sphereTube P lam h₀ h₁ hA hdet hOpen j
  refine ⟨D,h₃,hD,u,R,ρ,hρ,hρR,hu,hE,fun ε hε => ?_⟩
  obtain ⟨B,hB,hLift⟩ := hLift ε hε
  refine ⟨B,hB,fun η hη hηB => ?_⟩
  obtain ⟨f,hF⟩ := hLift η hη hηB
  let param := sphereBoxParameters hη hρ
  let F (x : Box) : unframedMovingBallComplement P lam j ε :=
    ⟨(f (param x)).val, (f (param x)).property⟩
  let σ : SmoothManifoldCube (Coordinates 5) (unframedMovingBallComplement P lam j ε) 5 :=
    { toFun := F
      smooth := by
        rw [← ContMDiff.subtypeVal_comp_iff]
        apply ContDiff.contMDiff
        change ContDiff ℝ ∞ (fun x : Box => (f (param x)).val)
        have hEq : (fun x : Box => (f (param x)).val) =
            movingSphereTubeChart P lam h₀ h₁ hA hdet j D ∘
              sphereBoxRadialRaw (H.cubic j) hη hρ u := funext fun x => hF (param x)
        rw [hEq]
        exact (movingSphereTubeChart_contDiff P lam h₀ h₁ hA hdet j D).comp
          (sphereBoxRadialRaw_contDiff _ hκ hη hρ hρR _ hu) }
  refine ⟨σ,fun x => hF (param x),fun i => ?_⟩
  by_cases hi : i = 3
  · subst i
    right
    have hCaps (e : ℝ) (he : e = 0 ∨ e = 1) :
        IsDegenerateManifoldCube (manifoldCubeFace σ 3 e) := by
      refine ⟨3, fun x t => ?_⟩
      exact congrArg f (sphereBoxParameters_faces_ignore_longitude hη hρ e he x t)
    exact ⟨hCaps 1 (Or.inr rfl), hCaps 0 (Or.inl rfl)⟩
  · left
    apply SmoothManifoldCube.ext
    funext x
    exact congrArg f (sphereBoxParameters_faces_periodic hη hρ i hi x)

#print axioms unframedMoving_exists_sphereBox

end
end MumfordUpstream.CubicAnalyticJets
