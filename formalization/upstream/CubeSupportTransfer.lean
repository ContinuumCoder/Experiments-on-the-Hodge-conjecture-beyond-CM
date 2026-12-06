import MumfordUpstream.GeometricConiveau
import MumfordUpstream.QuotientTrace

/-! # The projected trace step for coniveau two

This applies the trace identity in §2.1 to the support argument in §2.4.
On the actual common resolution the odd class is pushed through the
birational comparison and the quotient graph. The resulting normalized
projected image is the original class on the product of curves.
-/

namespace Mumford.Betti

noncomputable section

open CategoryTheory
open AlgebraicGeometry OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Cycles.Functoriality
open Mumford.Coniveau

/-- The support argument survives a proper family comparison of nonzero
degree. In particular the compact parameter curve can first be replaced by
a finite cover on which the Gaussian and cubic charts are identified. -/
theorem coniveau_of_odd_graph_transfer_of_trace {P W R X : Variety}
    {Q : Over Foundations.Scheme.ProjectiveSpace.complexBase}
    (p : R.toOver ⟶ P.toOver) (q : R.toOver ⟶ W.toOver)
    (f : P.toOver ⟶ Q) (r : W.toOver ⟶ Q) (hsquare : p ≫ f = q ≫ r)
    (π : X.toOver ⟶ W.toOver) (ι : X.toOver ⟶ X.toOver)
    (hpp : IsProper p.left) (hq : IsProper q.left)
    (hpres : UnitCap.Resolves p (Support.Construction.fullCycleSupport P))
    (hη : q.left (genericPoint R.carrier) = genericPoint W.carrier)
    (hpDim : 5 + 5 = 2 * P.complexDimension) (hwDim : 5 + 5 = 2 * W.complexDimension)
    (hrDim : 5 + 5 = 2 * R.complexDimension) (hxDim : 5 + 5 = 2 * X.complexDimension)
    (proj : Module.End ℚ (P.rationalCohomology 5)) (β : schemeBetti (ModuleCat.of ℚ ℚ) Q 5)
    (α : P.rationalCohomology 5) (hα : α = schemeBettiMap (ModuleCat.of ℚ ℚ) 5 f β)
    (hproj : proj α = α)
    (hdeg : q.left.residueDegree (genericPoint R.carrier) ≠ 0)
    (e : ℚ) (he : e ≠ 0)
    (hπtrace : ∀ v, pushforward π 5 5 5 hxDim hwDim (pullback π 5 v) = e • v)
    (hOdd : let x := pullback π 5 (pushforward q 5 5 5 hrDim hwDim (pullback p 5 α))
      pullback ι 5 x = -x)
    (hsupport : ∀ x, pullback ι 5 x = -x →
      proj (pushforward p 5 5 5 hrDim hpDim (pullback q 5 (pushforward π 5 5 5 hxDim hwDim x))) ∈
        geometricConiveau P 2 5) :
    α ∈ geometricConiveau P 2 5 := by
  let d : ℚ := q.left.residueDegree (genericPoint R.carrier)
  let a := pushforward q 5 5 5 hrDim hwDim (pullback p 5 α)
  have ht : pushforward p 5 5 5 hrDim hpDim (pullback q 5 a) = d • α := by
    dsimp only [a, d]
    rw [hα]
    exact graph_resolution_quotient_trace p q f r hsquare hpp hq hpres hη 5 5 hpDim hwDim hrDim β
  have hs := hsupport (pullback π 5 a) hOdd
  rw [hπtrace] at hs
  simp only [map_smul] at hs
  rw [ht, map_smul, hproj, smul_smul] at hs
  have hinv := (geometricConiveau P 2 5).smul_mem (e * d)⁻¹ hs
  rwa [inv_smul_smul₀ (mul_ne_zero he (Nat.cast_ne_zero.mpr hdeg))] at hinv

theorem coniveau_of_odd_graph_transfer {P W R X : Variety}
    {Q : Over Foundations.Scheme.ProjectiveSpace.complexBase}
    (p : R.toOver ⟶ P.toOver) (q : R.toOver ⟶ W.toOver)
    (f : P.toOver ⟶ Q) (r : W.toOver ⟶ Q) (hsquare : p ≫ f = q ≫ r)
    (π : X.toOver ⟶ W.toOver) (ι : X.toOver ⟶ X.toOver)
    (hpp : IsProper p.left) (hq : IsProper q.left) (hπp : IsProper π.left)
    (hpres : UnitCap.Resolves p (Support.Construction.fullCycleSupport P))
    (hπres : UnitCap.Resolves π (Support.Construction.fullCycleSupport W))
    (hη : q.left (genericPoint R.carrier) = genericPoint W.carrier)
    (hpDim : 5 + 5 = 2 * P.complexDimension) (hwDim : 5 + 5 = 2 * W.complexDimension)
    (hrDim : 5 + 5 = 2 * R.complexDimension) (hxDim : 5 + 5 = 2 * X.complexDimension)
    (proj : Module.End ℚ (P.rationalCohomology 5)) (β : schemeBetti (ModuleCat.of ℚ ℚ) Q 5)
    (α : P.rationalCohomology 5) (hα : α = schemeBettiMap (ModuleCat.of ℚ ℚ) 5 f β)
    (hproj : proj α = α)
    (hdeg : q.left.residueDegree (genericPoint R.carrier) ≠ 0)
    (hOdd : let x := pullback π 5 (pushforward q 5 5 5 hrDim hwDim (pullback p 5 α))
      pullback ι 5 x = -x)
    (hsupport : ∀ x, pullback ι 5 x = -x →
      proj (pushforward p 5 5 5 hrDim hpDim (pullback q 5 (pushforward π 5 5 5 hxDim hwDim x))) ∈
        geometricConiveau P 2 5) :
    α ∈ geometricConiveau P 2 5 :=
  coniveau_of_odd_graph_transfer_of_trace p q f r hsquare π ι hpp hq hpres hη hpDim hwDim hrDim hxDim
    proj β α hα hproj hdeg 1 one_ne_zero
    (fun v => (pushforward_pullback_of_resolution π hπp hπres 5 5 hxDim hwDim v).trans (one_smul _ _).symm)
    hOdd hsupport

end

#print axioms coniveau_of_odd_graph_transfer
#print axioms coniveau_of_odd_graph_transfer_of_trace

end Mumford.Betti
