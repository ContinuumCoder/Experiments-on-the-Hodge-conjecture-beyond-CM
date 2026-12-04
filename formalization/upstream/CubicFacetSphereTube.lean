import MumfordUpstream.CubicFacetAxisSupport
import Mumford.CyclicLocalAnalyticRoots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Polynomial

/-! An actual compact tube crossing the axis in the affine Newton
complement. Multiplication by the conjugate of the sphere coordinate
extends the formula through both poles of the sphere. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter Metric Polynomial Set Topology Mumford.CyclicPeriodField

noncomputable section
set_option maxHeartbeats 1800000

private def sphereHeight (x : ℂ × ℝ) : ℝ := ‖x.1‖ ^ 2 + x.2 ^ 2

/-- The real unit two-sphere in a complex coordinate and a real height. -/
def facetSphere : Set (ℂ × ℝ) := {x | sphereHeight x = 1}

theorem isCompact_facetSphere : IsCompact facetSphere := by
  have hC : Continuous sphereHeight :=
    (continuous_fst.norm.pow 2).add (continuous_snd.pow 2)
  refine (isCompact_closedBall (0 : ℂ × ℝ) 1).of_isClosed_subset
    (isClosed_eq hC continuous_const) ?_
  intro x hx
  change ‖x.1‖ ^ 2 + x.2 ^ 2 = 1 at hx
  rw [mem_closedBall, Prod.dist_eq, max_le_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
  constructor
  · nlinarith [sq_nonneg x.2, norm_nonneg x.1]
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖x.1‖]

instance : CompactSpace facetSphere := isCompact_iff_compactSpace.mp isCompact_facetSphere

private theorem facetSphere_norm_fst_le (x : facetSphere) : ‖x.val.1‖ ≤ 1 := by
  have hx := x.property
  change ‖x.val.1‖ ^ 2 + x.val.2 ^ 2 = 1 at hx
  nlinarith [sq_nonneg x.val.2, norm_nonneg x.val.1]

private theorem facetSphere_square_identity (x : facetSphere) :
    (x.val.2 : ℂ) ^ 2 + star x.val.1 * x.val.1 = 1 := by
  change (x.val.2 : ℂ) ^ 2 + (starRingEnd ℂ) x.val.1 * x.val.1 = 1
  rw [Complex.conj_mul']
  have h : x.val.2 ^ 2 + ‖x.val.1‖ ^ 2 = 1 := by
    have h' := x.property
    change ‖x.val.1‖ ^ 2 + x.val.2 ^ 2 = 1 at h'
    linarith
  exact_mod_cast h

/-- The first circle is the axis coordinate, and the second circle is
the value of the defining equation along the tube. -/
abbrev FacetSphereTube (ρ : ℝ) :=
  (sphere (0 : ℂ) ρ : Set ℂ) × (sphere (0 : ℂ) ρ : Set ℂ) × facetSphere

instance (ρ : ℝ) : CompactSpace (FacetSphereTube ρ) := by
  letI : CompactSpace (sphere (0 : ℂ) ρ) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  infer_instance

def facetRootDomain (R : ℝ) : Set (ℂ × ℂ × ℂ) :=
  ball (0 : ℂ) R ×ˢ (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R)

/-- An actual analytic square root on a polydisc, where the coordinates
are the two axis parameters and the value of the face equation. -/
theorem exists_facetAnalyticRoot (δ : ℂ) (φ ψ : ℂ[X])
    (hδ : δ ≠ 0) (hφ : φ.eval 0 = 0) (hψ : ψ.eval 0 = 0) :
    ∃ (u : ℂ × ℂ × ℂ → ℂ) (R : ℝ), 0 < R ∧
      AnalyticOnNhd ℂ u (facetRootDomain R) ∧
      ∀ x ∈ facetRootDomain R,
        (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ ∧ u x ≠ 0 := by
  let S (x : ℂ × ℂ × ℂ) := x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ
  have hS₀ : S 0 = -δ := by simp [S, hφ, hψ]
  have hSC : Continuous S :=
    ((continuous_snd.snd.sub (φ.continuous.comp continuous_fst)).sub
      (ψ.continuous.comp continuous_snd.fst)).sub continuous_const
  obtain ⟨v,hv,hv₀,hvEq⟩ := exists_analytic_nth_root_at (fun w => w) (-δ) 2
    analyticAt_id (neg_ne_zero.mpr hδ) (by decide)
  have hvNZ : ∀ᶠ w in 𝓝 (-δ), v w ≠ 0 :=
    hv.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hv₀)
  have hNear : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ × ℂ),
      v (S x)^2 = S x ∧ AnalyticAt ℂ v (S x) ∧ v (S x) ≠ 0 := by
    have h := hSC.continuousAt (x := (0 : ℂ × ℂ × ℂ))
    change Tendsto S (𝓝 0) (𝓝 (S 0)) at h
    rw [hS₀] at h
    exact h.eventually (hvEq.and (hv.eventually_analyticAt.and hvNZ))
  obtain ⟨R,hR,hBall⟩ := Metric.eventually_nhds_iff.mp hNear
  have hSub : facetRootDomain R ⊆ ball (0 : ℂ × ℂ × ℂ) R := by
    rintro x ⟨hx, hy, hz⟩
    simp only [mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero]
    exact max_lt (mem_ball.mp hx) (max_lt (mem_ball.mp hy) (mem_ball.mp hz))
  refine ⟨v ∘ S,R,hR,?_,fun x hx => ?_⟩
  swap
  · have hh := hBall (mem_ball.mp (hSub hx))
    exact ⟨hh.1,hh.2.2⟩
  intro x hx
  have hF : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.1) x := analyticAt_fst
  have hS : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.2) x := analyticAt_snd
  have hQ : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.2.1) x :=
    (analyticAt_fst (p := x.2)).comp hS
  have hV : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => x.2.2) x :=
    (analyticAt_snd (p := x.2)).comp hS
  have hEval (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun z => P.eval z) z :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P) z (mem_univ z)
  have hφA : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => φ.eval x.1) x :=
    AnalyticAt.comp (g := fun z => φ.eval z) (f := fun x : ℂ × ℂ × ℂ => x.1)
      (hEval φ x.1) hF
  have hψA : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ => ψ.eval x.2.1) x :=
    AnalyticAt.comp (g := fun z => ψ.eval z) (f := fun x : ℂ × ℂ × ℂ => x.2.1)
      (hEval ψ x.2.1) hQ
  have hSA : AnalyticAt ℂ S x :=
    ((hV.sub hφA).sub hψA).sub analyticAt_const
  exact AnalyticAt.comp (g := v) (f := S) (hBall (mem_ball.mp (hSub hx))).2.1 hSA

private def tubeRootArgument {ρ : ℝ} (x : FacetSphereTube ρ) : ℂ × ℂ × ℂ :=
  (x.1.val, (ρ : ℂ) * x.2.2.val.1, x.2.1.val)

private theorem tubeRootArgument_continuous (ρ : ℝ) :
    Continuous (tubeRootArgument (ρ := ρ)) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_const.mul ((continuous_subtype_val.comp continuous_snd.snd).fst)).prodMk
      (continuous_subtype_val.comp continuous_snd.fst))

private theorem tubeRootArgument_mem {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (x : FacetSphereTube ρ) : tubeRootArgument x ∈ facetRootDomain R := by
  have hQ : ‖x.1.val‖ = ρ := mem_sphere_zero_iff_norm.mp x.1.property
  have hV : ‖x.2.1.val‖ = ρ := mem_sphere_zero_iff_norm.mp x.2.1.property
  have hW : ‖(ρ : ℂ) * x.2.2.val.1‖ ≤ ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (facetSphere_norm_fst_le x.2.2)
  exact ⟨mem_ball_zero_iff.mpr (hQ.trans_lt hρR), mem_ball_zero_iff.mpr (hW.trans_lt hρR),
    mem_ball_zero_iff.mpr (hV.trans_lt hρR)⟩

/-- The sphere fills the two caps while the equation value is fixed.
The formula has no division by the sphere coordinate itself. -/
def facetSphereTubeCoordinates (κ : ℂ) (ρ : ℝ) (u : ℂ × ℂ × ℂ → ℂ)
    (x : FacetSphereTube ρ) : FacetCoordinates :=
  let e := u (tubeRootArgument x)
  let w := x.2.2.val.1
  let s := x.2.2.val.2
  ((s : ℂ) * e, star w * e^2 / (κ * x.1.val * (ρ : ℂ)), x.1.val, (ρ : ℂ) * w)

private theorem circlePoint_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (q : sphere (0 : ℂ) ρ) :
    q.val ≠ 0 := by
  have he : ‖q.val‖ = ρ := mem_sphere_zero_iff_norm.mp q.property
  intro h
  rw [h,norm_zero] at he
  exact (ne_of_gt hρ) he.symm

theorem facetSphereTubeCoordinates_equation (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ)
    (hU : ∀ x ∈ facetRootDomain R, (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ)
    (x : FacetSphereTube ρ) :
    let y := facetSphereTubeCoordinates κ ρ u x
    facetEquation κ δ φ ψ y.1 y.2.1 y.2.2.1 y.2.2.2 = x.2.1.val := by
  let e := u (tubeRootArgument x)
  let w := x.2.2.val.1
  let s := (x.2.2.val.2 : ℂ)
  let q := x.1.val
  let r := (ρ : ℂ)
  let v := x.2.1.val
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ)
  have hq : q ≠ 0 := circlePoint_ne_zero hρ x.1
  have he := hU _ (tubeRootArgument_mem hρ hρR x)
  change e^2 = v - φ.eval q - ψ.eval (r*w) - δ at he
  have hS : s^2 + star w * w = 1 := facetSphere_square_identity x.2.2
  change (s*e)^2 + κ * (star w * e^2 / (κ * q * r)) * q * (r*w) +
    φ.eval q + ψ.eval (r*w) + δ = v
  have hM : κ * (star w * e^2 / (κ * q * r)) * q * (r*w) = (star w * w) * e^2 := by
    have hn : κ*q*r ≠ 0 := mul_ne_zero (mul_ne_zero hκ hq) hr
    calc
      _ = (star w * e^2 / (κ*q*r)) * (κ * q * r) * w := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hn]; ring
  rw [hM, mul_pow, ← add_mul, hS, one_mul, he]
  ring

theorem facetSphereTubeCoordinates_continuous (κ : ℂ)
    (hκ : κ ≠ 0) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : ContinuousOn u (facetRootDomain R)) :
    Continuous (facetSphereTubeCoordinates κ ρ u) := by
  have hE : Continuous (u ∘ tubeRootArgument (ρ := ρ)) :=
    continuousOn_univ.mp
      (hu.comp (tubeRootArgument_continuous ρ).continuousOn
        (fun x _ => tubeRootArgument_mem hρ hρR x))
  have hq : Continuous (fun x : FacetSphereTube ρ => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun x : FacetSphereTube ρ => x.2.2.val.1) :=
    (continuous_subtype_val.comp continuous_snd.snd).fst
  have hs : Continuous (fun x : FacetSphereTube ρ => (x.2.2.val.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd.snd).snd
  exact (hs.mul hE).prodMk <|
    ((continuous_star.comp hw).mul (hE.pow 2)).div
      ((continuous_const.mul hq).mul continuous_const)
      (fun x => mul_ne_zero (mul_ne_zero hκ (circlePoint_ne_zero hρ x.1))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ))) |>.prodMk (hq.prodMk (continuous_const.mul hw))

/-- The compact tube is a genuine continuous map into the affine
complement, with a specified nonzero value of the original equation. -/
theorem exists_facetSphereTube (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) (hδ : δ ≠ 0) (hφ : φ.eval 0 = 0) (hψ : ψ.eval 0 = 0) :
    ∃ (R : ℝ), 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ∃ f : C(FacetSphereTube ρ, facetComplement κ δ φ ψ),
        ∀ x, facetEquation κ δ φ ψ (f x).val.1 (f x).val.2.1 (f x).val.2.2.1
          (f x).val.2.2.2 = x.2.1.val := by
  obtain ⟨u,R,hR,hC,hU⟩ := exists_facetAnalyticRoot δ φ ψ hδ hφ hψ
  refine ⟨R,hR,fun ρ hρ hρR => ?_⟩
  have hE := facetSphereTubeCoordinates_equation κ δ φ ψ hκ hρ hρR u (fun x hx => (hU x hx).1)
  have hP (x : FacetSphereTube ρ) :
      facetEquation κ δ φ ψ (facetSphereTubeCoordinates κ ρ u x).1
        (facetSphereTubeCoordinates κ ρ u x).2.1 (facetSphereTubeCoordinates κ ρ u x).2.2.1
        (facetSphereTubeCoordinates κ ρ u x).2.2.2 ≠ 0 :=
    (hE x).trans_ne (circlePoint_ne_zero hρ x.2.1)
  refine ⟨⟨fun x => ⟨facetSphereTubeCoordinates κ ρ u x, hP x⟩,
    (facetSphereTubeCoordinates_continuous κ hκ hρ hρR u hC.continuousOn).subtype_mk _⟩, hE⟩

#print axioms exists_facetSphereTube

end

end MumfordUpstream.CubicFacetPoleResidues
