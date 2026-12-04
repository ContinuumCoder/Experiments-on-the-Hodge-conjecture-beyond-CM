import MumfordUpstream.CubicSphereBoxAxisCube

/-! A single radial disk for the compact sphere family over an axis
contour in the actual normalized local equation. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Metric Polynomial Set Topology
open Mumford.Cubic MumfordUpstream.CubicWeightedPoleChart
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 2500000

private abbrev Box := Fin 5 → ℝ
private abbrev AxisSphereTube (ρ : ℝ) :=
  Icc (0 : ℝ) 1 × (sphere (0 : ℂ) ρ : Set ℂ) × facetSphere

theorem axisSpherePoint_initial (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hf : QuarticFaceTests δ f) (hκ : κ ≠ 0) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (q : ℝ → ℂ) (hq : ∀ t, q t ≠ 0) (u : ℝ → ℂ × ℂ → ℂ)
    (hEq : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      (u t p)^2 = p.2 - (f .q).eval (q t) - (f .r).eval p.1 - δ)
    (t : ℝ) (v : ℂ) (hv : v ∈ sphere 0 ρ) (w : ℂ × ℝ) (hw : w ∈ facetSphere)
    (F : MvPolynomial NewtonVariable ℂ)
    (hInitial : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F =
      compactInitialFace κ δ f (fun i => (firstCompactFacetWeight i : ℝ)) 4) :
    MvPolynomial.eval (axisSpherePoint κ ρ q u t v w)
      (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) = v := by
  rw [hInitial]
  exact (compactFirstFacet_eval κ δ f hf _ _ _ _).trans
    (axisSpherePoint_equation κ δ ρ (f .q) (f .r) q u t v w hκ hρ (hq t) hw
      (hEq _ _ (axisSphere_transverse_mem hρ hρR hv hw)))

/-- The same positive radial size works uniformly for all points of the
axis sphere family. Its value can be decreased to fit every deleted ball. -/
theorem axisSphere_exists_radial_safe (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hf : QuarticFaceTests δ f) (hκ : κ ≠ 0) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (q : ℝ → ℂ) (hQ : ContDiff ℝ ∞ q) (hQp : Function.Periodic q 1) (hq : ∀ t, q t ≠ 0)
    (u : ℝ → ℂ × ℂ → ℂ) (hUp : Function.Periodic u 1)
    (hC : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (t,p))
    (hEq : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      (u t p)^2 = p.2 - (f .q).eval (q t) - (f .r).eval p.1 - δ)
    (F : MvPolynomial NewtonVariable ℂ)
    (hMin : ∀ m ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight m)
    (hInitial : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F =
      compactInitialFace κ δ f (fun i => (firstCompactFacetWeight i : ℝ)) 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (t : ℝ) (v : ℂ) (_ : v ∈ sphere 0 ρ) (w : ℂ × ℝ) (_ : w ∈ facetSphere)
        (s : ℂ) (_ : s ∈ closedBall 0 η) (_ : s ≠ 0),
          let x := fun i => s^firstCompactFacetWeight i * axisSpherePoint κ ρ q u t v w i
          x ∈ ball 0 ε ∧ MvPolynomial.eval x F ≠ 0 := by
  letI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (sphere (0 : ℂ) ρ) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let T := AxisSphereTube ρ
  let g (x : T) := axisSpherePoint κ ρ q u x.1.val x.2.1.val x.2.2.val
  let b (x : T) : ℝ × (ℂ × ℂ) := (x.1.val,(ρ : ℂ)*x.2.2.val.1,x.2.1.val)
  have hT : Continuous (fun x : T => x.1.val) := continuous_subtype_val.comp continuous_fst
  have hV : Continuous (fun x : T => x.2.1.val) := continuous_subtype_val.comp continuous_snd.fst
  have hW : Continuous (fun x : T => x.2.2.val) := continuous_subtype_val.comp continuous_snd.snd
  have hB : Continuous b := hT.prodMk ((continuous_const.mul hW.fst).prodMk hV)
  let U (x : T) := u (b x).1 (b x).2
  have hU : Continuous U := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h : ContinuousAt (fun z : ℝ × (ℂ × ℂ) => u z.1 z.2) (b x) :=
      (hC _ _ (axisSphere_transverse_mem hρ hρR x.2.1.property x.2.2.property)).continuousAt
    exact h.comp hB.continuousAt
  have hq' : Continuous (fun x : T => q x.1.val) := hQ.continuous.comp hT
  have hρ₀ : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    cases i
    · exact (Complex.continuous_ofReal.comp hW.snd).mul hU
    · exact continuous_const
    · exact ((continuous_star.comp hW.fst).mul (hU.pow 2)).div
        ((continuous_const.mul hq').mul continuous_const)
        (fun x => mul_ne_zero (mul_ne_zero hκ (hq x.1.val)) hρ₀)
    · exact hq'
    · exact continuous_const.mul hW.fst
  let A := range g
  have hA : IsCompact A := isCompact_range hg
  have hFace : ∀ x ∈ A,
      MvPolynomial.eval x (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) ≠ 0 := by
    rintro _ ⟨x,rfl⟩
    change MvPolynomial.eval (axisSpherePoint κ ρ q u x.1.val x.2.1.val x.2.2.val) _ ≠ 0
    rw [axisSpherePoint_initial κ δ f hf hκ hρ hρR q hq u hEq _ _ x.2.1.property _
      x.2.2.property F hInitial]
    intro hv
    have hV : ‖x.2.1.val‖ = ρ := mem_sphere_zero_iff_norm.mp x.2.1.property
    rw [hv,norm_zero] at hV
    exact (ne_of_gt hρ) hV.symm
  obtain ⟨d,hd,hDisk⟩ := exists_uniform_punctured_weightedChart firstCompactFacetWeight 4 F hMin A hA hFace
  have hw (i : NewtonVariable) : firstCompactFacetWeight i ≠ 0 := by cases i <;> decide
  obtain ⟨c,hc,hBall⟩ := exists_uniform_weightedRadial_mem_nhds firstCompactFacetWeight hw A hA
    (ball 0 ε) isOpen_ball (mem_ball_self hε)
  refine ⟨min d c / 2,half_pos (lt_min hd hc),fun t v hv w hw s hs hs₀ => ?_⟩
  have hSmall := (mem_closedBall_zero_iff.mp hs).trans_lt (half_lt_self (lt_min hd hc))
  let t' := t - ((⌊t⌋ : ℤ) : ℝ)
  have ht' : t' ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t),sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one t])⟩
  have hq' : q t' = q t := by simpa only [t',mul_one] using hQp.sub_int_mul_eq (x := t) ⌊t⌋
  have hu' : u t' = u t := by simpa only [t',mul_one] using hUp.sub_int_mul_eq (x := t) ⌊t⌋
  have hMem : axisSpherePoint κ ρ q u t v w ∈ A := by
    refine ⟨(⟨t',ht'⟩,⟨v,hv⟩,⟨w,hw⟩),?_⟩
    change axisSpherePoint κ ρ q u t' v w = _
    simp only [axisSpherePoint,hq',hu']
  exact ⟨hBall _ hMem _ (hSmall.trans_le (min_le_right _ _)),
    hDisk _ hMem _ hs₀ (hSmall.trans_le (min_le_left _ _))⟩

#print axioms axisSphere_exists_radial_safe

end
end MumfordUpstream.CubicFacetPoleResidues
