import OAI.AlgebraicGeometry.ComplexPoints.Analytic.PresentationPointTopology
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold

/-! A holomorphic graph chart with coordinate projections gives a chart
of the ordinary regular affine atlas of the quotient algebra. -/

namespace MumfordUpstream.HypersurfaceProjectionRegularChart

open Set MvPolynomial
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PresentationPointTopology
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {ι : Type} (P : MvPolynomial ι ℂ)

abbrev relationIdeal := Ideal.span (range (fun _ : Unit => P))
abbrev CoordinateRing := MvPolynomial ι ℂ ⧸ relationIdeal P
abbrev ZeroLocus := {z : ι → ℂ // eval z P = 0}

def pointHomeomorph : affineComplexPoints (CoordinateRing P) ≃ₜ ZeroLocus P := by
  let Q := (fun _ : Unit => P)
  have h : ({z : ι → ℂ | ∀ j : Unit, eval z (Q j) = 0} : Set (ι → ℂ)) =
      {z | eval z P = 0} := by
    ext z
    exact ⟨fun hz => hz (),fun hz _ => hz⟩
  exact (equationsComplexPointsHomeomorph Q).trans (Homeomorph.setCongr h)

theorem pointHomeomorph_coordinate (x : affineComplexPoints (CoordinateRing P)) (j : ι) :
    (pointHomeomorph P x).val j = x (Ideal.Quotient.mk (relationIdeal P) (X j)) := rfl

private theorem pointHomeomorph_symm_eval (z : ZeroLocus P) (f : MvPolynomial ι ℂ) :
    (pointHomeomorph P).symm z (Ideal.Quotient.mk (relationIdeal P) f) = eval z.val f := by
  let χ := (pointHomeomorph P).symm z
  have h : χ.toRingHom.comp (Ideal.Quotient.mk (relationIdeal P)) = eval z.val := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change χ (algebraMap ℂ (CoordinateRing P) c) = eval z.val (C c)
      rw [χ.commutes,eval_C]
      rfl
    · intro j
      change χ (Ideal.Quotient.mk (relationIdeal P) (X j)) = eval z.val (X j)
      rw [eval_X,← pointHomeomorph_coordinate P χ j]
      exact congrArg (fun w : ZeroLocus P => w.val j) ((pointHomeomorph P).apply_symm_apply z)
  exact DFunLike.congr_fun h f

/-- A chart described by free coordinate variables is in the regular
affine atlas as soon as the actual inverse coordinates are holomorphic. -/
theorem affineRegularAtlas_of_coordinateProjection [Fintype ι] {n : ℕ} (j : Fin n → ι)
    (e : OpenPartialHomeomorph (ZeroLocus P) (Fin n → ℂ))
    (hCoord : ∀ z ∈ e.source, ∀ i, e z i = z.val (j i))
    (hInv : ContDiffOn ℂ ω (fun z => (e.symm z).val) e.target) :
    ((pointHomeomorph P).toOpenPartialHomeomorph.trans e) ∈
      SmoothSchemeManifold.affineRegularAtlas (CoordinateRing P) n := by
  let c := (pointHomeomorph P).toOpenPartialHomeomorph.trans e
  have hTarget : c.target = e.target := by
    ext x
    simp [c]
  refine ⟨?_,⟨1,fun x _ => by simp,?_⟩⟩
  · intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    change ContDiffOn ℂ ω (fun z => c.symm z (Ideal.Quotient.mk (relationIdeal P) f)) c.target
    rw [hTarget]
    apply ((PolynomialImplicit.contDiff_polynomial_eval f ω).contDiffOn.comp hInv
      (fun _ _ => Set.mem_univ _)).congr
    intro z _
    exact pointHomeomorph_symm_eval P (e.symm z) f
  · intro i
    refine ⟨Ideal.Quotient.mk (relationIdeal P) (X (j i)),0,?_⟩
    intro x hx
    have hx' : pointHomeomorph P x ∈ e.source := hx.2
    change e (pointHomeomorph P x) i = x (Ideal.Quotient.mk (relationIdeal P) (X (j i))) / (x 1)^0
    rw [hCoord _ hx',pow_zero,div_one,pointHomeomorph_coordinate]

#print axioms affineRegularAtlas_of_coordinateProjection

end
end MumfordUpstream.HypersurfaceProjectionRegularChart
