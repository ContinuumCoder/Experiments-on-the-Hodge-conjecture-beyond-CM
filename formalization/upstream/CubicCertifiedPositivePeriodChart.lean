import MumfordUpstream.CubicPrimitivePeriodChart
import MumfordUpstream.CyclicPeriodPositiveMarking

/-! The nonempty open of certified branch parameters gives positive
lines for the actual compact cup pairing in a fixed period space. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_certified_positive_period_chart (b : CoverType) (ζ : ℂ)
    (hζ : ζ ^ b.coverDegree = 1) (hζprim : IsPrimitiveRoot ζ b.coverDegree) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ),
      let p := (fixedBranchSlice a lambdaValue x).points
      ∃ (hp : Function.Injective p)
        (e : compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹ ≃ₗ[ℂ] (Fin 6 → ℂ))
        (U : Set (Fin 5 → ℂ)),
        IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U,
          let u := (e.symm (Fin.cons 1 y)).val
          0 < (compactPeriodCupForm b p hp u u).re ∧
          ∃ s : Fin 5 → ℂ, (fixedBranchSlice a lambdaValue (x + s)).toPlaneParameter ∈ certifiedCubicPlaneParameters := by
  obtain ⟨a,lambdaValue,x,hp,W,U,hOpen,hNonempty,e,_,hImage⟩ :=
    exists_certified_reference_primitivePeriodCoordinates b ζ hζ hζprim
  let p := (fixedBranchSlice a lambdaValue x).points
  let H := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹
  have hRank : Module.finrank ℂ H = 6 :=
    e.finrank_eq.trans (by simp)
  refine ⟨a,lambdaValue,x,hp,e,U,hOpen,hNonempty,?_⟩
  intro y hy
  obtain ⟨s,hq,hCert,_,g,α,hα,_,hg,u,hu,h₀,hRatio⟩ := hImage y hy
  let q := (fixedBranchSlice a lambdaValue (x + s)).points
  have hU₀ : u.val ≠ 0 := by
    intro he
    have h0 : u = 0 := Subtype.ext he
    apply h₀
    rw [h0, map_zero]
    rfl
  have hα₀ : α ≠ 0 := by
    intro he
    apply hU₀
    rw [hu, he, map_zero]
  have hHol := integralProjectiveBetti_H1_targetFiltration_le_pure (compactPeriodVariety b q hq) hα
  have hPos := compactPeriodCupForm_positive b q hq α hHol hα₀
  obtain ⟨r,hr,hPair⟩ := compactPeriodCupForm_positive_scale_of_marking b hp hq ζ hζ hζprim hRank g hg
  have hUP : 0 < (compactPeriodCupForm b p hp u.val u.val).re := by
    rw [hu, hPair]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using mul_pos hr hPos
  let c := (e u 0)⁻¹
  have hVector : Fin.cons 1 y = c • e u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (1 : ℂ) = c * e u 0
      exact (inv_mul_cancel₀ h₀).symm
    · change y j = c * e u j.succ
      have he := congrFun hRatio j
      change e u j.succ / e u 0 = y j at he
      simpa only [c, div_eq_mul_inv, mul_comm] using he.symm
  have hNormalized : e.symm (Fin.cons 1 y) = c • u := by
    rw [hVector, map_smul, e.symm_apply_apply]
  refine ⟨?_, ⟨s,hCert⟩⟩
  rw [hNormalized, Submodule.coe_smul]
  exact compactPeriodCupForm_positive_smul b p hp c (inv_ne_zero h₀) u.val hUP

#print axioms exists_certified_positive_period_chart

end

end MumfordUpstream.CubicAmbientTopology
