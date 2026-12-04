import MumfordUpstream.FiniteCoverCochainTrace
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! # Base change for the actual finite covering trace -/

namespace MumfordUpstream.FiniteCoverTraceBaseChange

open CategoryTheory Limits
open MumfordUpstream.CoveringLifts MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev cochains (Z : TopCat.{0}) := Basic.singularCochains Q Z
private abbrev simplex (Z : TopCat.{0}) (n : ℕ) := (TopCat.toSSet.obj Z) _⦋n⦌
private abbrev eval {Z : TopCat.{0}} {n : ℕ} (s : simplex Z n) :=
  Coefficients.simplicialEvaluation (TopCat.toSSet.obj Z) Q s

variable {E X A B : TopCat.{0}} {p : E ⟶ X} {w : A ⟶ B}
  {i : A ⟶ E} {j : B ⟶ X} (h : IsPullback i w p j)

private def liftPullbackEquiv {T : TopCat.{0}} (s : T ⟶ B) :
    Lift w s ≃ Lift p (s ≫ j) where
  toFun t := ⟨t.val ≫ i, by rw [Category.assoc, h.w, ← Category.assoc, t.property]⟩
  invFun t := ⟨h.lift t.val s t.property, h.lift_snd _ _ _⟩
  left_inv t := by
    apply Subtype.ext
    apply h.hom_ext
    · exact h.lift_fst _ _ _
    · exact (h.lift_snd _ _ _).trans t.property.symm
  right_inv t := Subtype.ext (h.lift_fst _ _ _)

variable (P : FiniteCover p) (P' : FiniteCover w)

include h in
/-- Pulling a finite covering back in a cartesian square commutes with the
sum over actual singular lifts. This applies to closed fibres and opens. -/
theorem trace_baseChange : trace P ≫ Functor.singularPullback Q j =
    Functor.singularPullback Q i ≫ trace P' := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply OAI.AlgebraicTopology.Products.Cup.cochain_ext (TopCat.toSSet.obj B) Q
  intro s
  let t : simplex X n := ULift.up (s.down ≫ j)
  change eval s ((Functor.singularPullback Q j).f n (traceDegree P n a)) =
    eval s (traceDegree P' n ((Functor.singularPullback Q i).f n a))
  have hE : eval s ((Functor.singularPullback Q j).f n (traceDegree P n a)) =
    eval t (traceDegree P n a) :=
    Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map j) (traceDegree P n a) s
  rw [hE, traceDegree_eval, traceDegree_eval]
  let := liftFintype P t
  let := liftFintype P' s
  let e := liftPullbackEquiv h s.down
  apply (Fintype.sum_equiv e
    (fun u => eval (ULift.up u.val : simplex A n) ((Functor.singularPullback Q i).f n a))
    (fun u => eval (ULift.up u.val : simplex E n) a) ?_).symm
  intro u
  exact Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map i) a (ULift.up u.val)

include h in
theorem cohomology_trace_baseChange (n : ℕ) :
    HomologicalComplex.homologyMap (trace P) n ≫ Functor.singularCohomologyPullback Q j n =
      Functor.singularCohomologyPullback Q i n ≫ HomologicalComplex.homologyMap (trace P') n := by
  change _ ≫ HomologicalComplex.homologyMap (Functor.singularPullback Q j) n =
    HomologicalComplex.homologyMap (Functor.singularPullback Q i) n ≫ _
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, trace_baseChange h P P']

#print axioms trace_baseChange
#print axioms cohomology_trace_baseChange

end

end MumfordUpstream.FiniteCoverTraceBaseChange
