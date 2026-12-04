import MumfordUpstream.CubicFacetSphereTube
import MumfordUpstream.CubicUniformRadialChart
import MumfordUpstream.CubicWeightedRadialResidue

/-! The compact affine sphere tube lifts to arbitrarily small
complement neighbourhoods of both singular points of the cubic family. -/

namespace MumfordUpstream.CubicWeightedPoleChart

open Complex Filter Metric Polynomial Set Topology
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicFacetPoleResidues

noncomputable section
set_option maxHeartbeats 2400000

private theorem firstFacetWeights_supporting :
    NewtonSupportingWeight (fun i => (firstCompactFacetWeight i : ℝ)) 4 := by
  refine ⟨by norm_num, by norm_num [firstCompactFacetWeight], ?_, by norm_num [firstCompactFacetWeight], ?_, ?_⟩
  · norm_num [cubicWeight, firstCompactFacetWeight]
  · intro a
    cases a <;> norm_num [NewtonAxis.coordinate, firstCompactFacetWeight]
  · exact Or.inl (by norm_num [firstCompactFacetWeight])

private theorem firstFacetWeights_cast (d : NewtonVariable →₀ ℕ) :
    Finsupp.weight (fun i => (firstCompactFacetWeight i : ℝ)) d =
      ((Finsupp.weight firstCompactFacetWeight d : ℕ) : ℝ) := by
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  simp [Nat.cast_sum, nsmul_eq_mul]

theorem firstFacet_minAndInitial (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    let F := normalizedLocalPolynomial κ δ f + G
    (∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d) ∧
      MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F =
        compactInitialFace κ δ f (fun i => (firstCompactFacetWeight i : ℝ)) 4 := by
  let F := normalizedLocalPolynomial κ δ f + G
  refine ⟨?_, ?_⟩
  · intro d hd
    by_contra! h
    have hLT : Finsupp.weight (fun i => (firstCompactFacetWeight i : ℝ)) d < 4 := by
      rw [firstFacetWeights_cast]
      exact_mod_cast h
    have hz := normalized_with_remainder_component_zero_below firstFacetWeights_supporting hLT κ δ f G hG
    have hC := congrArg (fun Q : MvPolynomial NewtonVariable ℂ => Q.coeff d) hz
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hC
    exact (MvPolynomial.mem_support_iff.mp hd) hC
  · have hComp : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F =
        MvPolynomial.weightedHomogeneousComponent (fun i => (firstCompactFacetWeight i : ℝ)) 4 F := by
      ext d
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_weightedHomogeneousComponent,
        firstFacetWeights_cast]
      norm_cast
    rw [hComp, initial_normalizedLocalPolynomial_add_high_degree firstFacetWeights_supporting κ δ f G hG]

private theorem continuous_weightedRadial {ι : Type*} (w : ι → ℕ) :
    Continuous (fun x : (ι → ℂ) × ℂ => fun i => x.2 ^ w i * x.1 i) :=
  continuous_pi fun i => (continuous_snd.pow _).mul ((continuous_apply i).comp continuous_fst)

/-- Weighted radial contraction towards zero is uniform on compact sets
when all the weights are positive. -/
theorem exists_uniform_weightedRadial_mem_nhds {ι : Type*}
    (w : ι → ℕ) (hw : ∀ i, w i ≠ 0)
    (A : Set (ι → ℂ)) (hA : IsCompact A)
    (B : Set (ι → ℂ)) (hB : IsOpen B) (hz : (0 : ι → ℂ) ∈ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ v ∈ A, ∀ s : ℂ, ‖s‖ < R →
      (fun i => s ^ w i * v i) ∈ B := by
  let S : Set ((ι → ℂ) × ℂ) := {x | (fun i => x.2 ^ w i * x.1 i) ∈ B}
  have hS : IsOpen S := hB.preimage (continuous_weightedRadial w)
  have hz' (v : ι → ℂ) : (v, (0 : ℂ)) ∈ S := by
    change (fun i => (0 : ℂ) ^ w i * v i) ∈ B
    have h0 : (fun i => (0 : ℂ) ^ w i * v i) = (0 : ι → ℂ) := by
      funext i
      change (0 : ℂ) ^ w i * v i = 0
      rw [zero_pow (hw i), zero_mul]
    rw [h0]
    exact hz
  have hN : S ∈ (𝓝ˢ A) ×ˢ 𝓝 (0 : ℂ) := hA.mem_nhdsSet_prod_of_forall
    (fun v _ => by rw [← nhds_prod_eq]; exact hS.mem_nhds (hz' v))
  obtain ⟨U,hU,V,hV,hProd⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨R, hR, fun v hv s hs => ?_⟩
  have hs' : s ∈ V := hBall (mem_ball_zero_iff.mpr hs)
  have hp : (v,s) ∈ U ×ˢ V := ⟨subset_of_mem_nhdsSet hU hv, hs'⟩
  exact hProd hp

theorem continuous_firstFacetFamily {X : Type*} [TopologicalSpace X]
    (f : X → FacetCoordinates) (h : Continuous f) :
    Continuous (fun x => firstFacetCoordinates (f x).1 (f x).2.1 (f x).2.2.1 (f x).2.2.2) := by
  apply continuous_pi
  intro i
  cases i
  · exact h.fst
  · exact continuous_const
  · exact h.snd.fst
  · exact h.snd.snd.fst
  · exact h.snd.snd.snd

/-- The explicit sphere coordinates, with the radial coordinate fixed to one. -/
def facetSphereWeightedCoordinates (κ : ℂ) (ρ : ℝ) (u : ℂ × ℂ × ℂ → ℂ)
    (x : FacetSphereTube ρ) : NewtonVariable → ℂ :=
  let y := facetSphereTubeCoordinates κ ρ u x
  firstFacetCoordinates y.1 y.2.1 y.2.2.1 y.2.2.2

/-- An actual compact radial tube, with source a three-torus times a
two-sphere, in every ball about each corrected finite-chart singularity. -/
theorem movingFirstFacet_exists_sphereTube
    (T : PlaneRows ℂ) (lam : ℂ)
    (h₀ : T.entries 0 2 ≠ 0) (h₁ : T.entries 1 2 ≠ 0)
    (hA : (coefficients T lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation T lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint T lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen)
    (j : Fin 2) :
    let H := configurationNewtonAtPoint T lam h₀ h₁ hA hdet
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∃ (u : ℂ × ℂ × ℂ → ℂ) (R ρ : ℝ), 0 < ρ ∧ ρ < R ∧
        AnalyticOnNhd ℂ u (facetRootDomain R) ∧
        (∀ x ∈ facetRootDomain R,
          (u x)^2 = x.2.2 - (H.quartic j .q).eval x.1 - (H.quartic j .r).eval x.2.1 -
            H.constant j ∧ u x ≠ 0) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → η < B →
          let eqn := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
            (branchCorrection D (actualFramedBranchEquation T lam h₀ h₁ hA hdet j))
          ∃ f : C((sphere (0 : ℂ) η : Set ℂ) × FacetSphereTube ρ,
              {v : NewtonVariable → ℂ // v ∈ ball 0 ε ∧ MvPolynomial.eval v eqn ≠ 0}),
            ∀ x i, (f x).val i = x.1.val ^ firstCompactFacetWeight i *
              facetSphereWeightedCoordinates (H.cubic j) ρ u x.2 i := by
  let H := configurationNewtonAtPoint T lam h₀ h₁ hA hdet
  have hCertificate : H.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp hOpen
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hCertificate j
  have hq : (H.quartic j .q).eval 0 = 0 :=
    (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (hTests.const _)
  have hr : (H.quartic j .r).eval 0 = 0 :=
    (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (hTests.const _)
  obtain ⟨u,R,hR,hU,hEq⟩ := exists_facetAnalyticRoot (H.constant j)
    (H.quartic j .q) (H.quartic j .r) hTests.delta_ne_zero hq hr
  have hρ : 0 < R/2 := half_pos hR
  have hρR : R/2 < R := half_lt_self hR
  let g := facetSphereWeightedCoordinates (H.cubic j) (R/2) u
  have hg : Continuous g :=
    continuous_firstFacetFamily _ (facetSphereTubeCoordinates_continuous _ hκ hρ hρR u
      hU.continuousOn)
  let A := range g
  have hA' : IsCompact A := isCompact_range hg
  obtain ⟨D,G,ht,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open T lam h₀ h₁ hA hdet hOpen j
  let Q := normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G
  obtain ⟨hMin,hInitial⟩ := firstFacet_minAndInitial (H.cubic j) (H.constant j) (H.quartic j) G hG
  have hFace : ∀ v ∈ A,
      MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 Q) ≠ 0 := by
    rintro v ⟨x,rfl⟩
    rw [hInitial]
    have hE := facetSphereTubeCoordinates_equation _ _ _ _ hκ hρ hρR u
      (fun p hp => (hEq p hp).1) x
    have hV : x.2.1.val ≠ 0 := by
      have h := mem_sphere_zero_iff_norm.mp x.2.1.property
      intro hv
      rw [hv,norm_zero] at h
      exact (ne_of_gt hρ) h.symm
    exact ((compactFirstFacet_eval _ _ _ hTests _ _ _ _).trans hE).trans_ne hV
  obtain ⟨b,hb,hPuncture⟩ := exists_uniform_punctured_weightedChart
    firstCompactFacetWeight 4 Q hMin A hA' hFace
  refine ⟨D,ht,hD,u,R,R/2,hρ,hρR,hU,hEq,fun ε hε => ?_⟩
  have hw (i : NewtonVariable) : firstCompactFacetWeight i ≠ 0 := by
    cases i <;> decide
  obtain ⟨c,hc,hBall⟩ := exists_uniform_weightedRadial_mem_nhds firstCompactFacetWeight hw A hA'
    (ball 0 ε) isOpen_ball (mem_ball_self hε)
  refine ⟨min b c, lt_min hb hc, fun η hη hηmin => ?_⟩
  have hηb : η < b := hηmin.trans_le (min_le_left b c)
  have hηc : η < c := hηmin.trans_le (min_le_right b c)
  let k (x : (sphere (0 : ℂ) η : Set ℂ) × FacetSphereTube (R/2)) : NewtonVariable → ℂ :=
    fun i => x.1.val ^ firstCompactFacetWeight i * g x.2 i
  have hk : Continuous k := (continuous_weightedRadial _).comp
    ((hg.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
  dsimp only
  rw [hForm]
  have hk' (x : (sphere (0 : ℂ) η : Set ℂ) × FacetSphereTube (R/2)) :
      k x ∈ ball 0 ε ∧ MvPolynomial.eval (k x) Q ≠ 0 := by
    have hs : ‖x.1.val‖ = η := mem_sphere_zero_iff_norm.mp x.1.property
    have hs₀ : x.1.val ≠ 0 := by
      intro h
      rw [h,norm_zero] at hs
      exact (ne_of_gt hη) hs.symm
    exact ⟨hBall _ (mem_range_self _) _ (hs.trans_lt hηc),
      hPuncture _ (mem_range_self _) _ hs₀ (hs.trans_lt hηb)⟩
  exact ⟨⟨fun x => ⟨k x, hk' x⟩, hk.subtype_mk _⟩, fun _ _ => rfl⟩

#print axioms movingFirstFacet_exists_sphereTube

end
end MumfordUpstream.CubicWeightedPoleChart
