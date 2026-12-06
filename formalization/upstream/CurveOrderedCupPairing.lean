import MumfordUpstream.AuxiliaryCurveProductPullback
import MumfordUpstream.PairingCupGrouping
import MumfordUpstream.BranchGysin
import MumfordUpstream.MultilinearPairingProjection
import Mathlib.LinearAlgebra.Multilinear.Curry

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Mumford.GeometricCorrespondences Mumford.ExternalCupKoszul
open Products.CupCohomology Products.CupCohomologyAlgebra
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev cup (X : Variety) (p q : ℕ) :=
  singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) p q

private abbrev degreeCast (X : Variety) {m n : ℕ} (h : m = n) :=
  cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (ModuleCat.of ℚ ℚ) h

private theorem orderedCup_one (X : Variety) (v : Fin 1 → X.rationalCohomology 1) :
    orderedDegreeOneCup X 1 v = v 0 := by
  change cup X 0 1 (Cycles.Functoriality.UnitCap.cohomologyUnit X) (v 0) = v 0
  exact cohomologyCupUnit_cup (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (v 0)

private theorem orderedCup_cast (X : Variety) {m n : ℕ} (e : m = n)
    (v : Fin m → X.rationalCohomology 1) :
    degreeCast X e (orderedDegreeOneCup X m v) =
      orderedDegreeOneCup X n (fun i => v (Fin.cast e.symm i)) := by
  cases e
  rfl

/-- The left-associated cup of a nonempty sequence of degree-one
classes is multilinear in its actual cohomology arguments. -/
def orderedCupMultilinear (X : Variety) : (n : ℕ) →
    ScalarMultilinearMap ℚ (fun _ : Fin (n + 1) => X.rationalCohomology 1) (X.rationalCohomology (n + 1))
  | 0 =>
    { toFun := fun v => v 0
      map_update_add' := by
        intro _ m i x y
        have h : i = 0 := Fin.eq_zero i
        subst i
        simp
      map_update_smul' := by
        intro _ m i r x
        have h : i = 0 := Fin.eq_zero i
        subst i
        simp }
  | n + 1 => ((cup X (n + 1) 1).compMultilinearMap (orderedCupMultilinear X n)).uncurryRight

theorem orderedCupMultilinear_apply (X : Variety) (n : ℕ) (v : Fin (n + 1) → X.rationalCohomology 1) :
    orderedCupMultilinear X n v = orderedDegreeOneCup X (n + 1) v := by
  induction n with
  | zero => exact (orderedCup_one X v).symm
  | succ n ih =>
    change cup X (n + 1) 1 (orderedCupMultilinear X n (Fin.init v)) (v (Fin.last (n + 1))) =
      cup X (n + 1) 1 (orderedDegreeOneCup X (n + 1) (Fin.init v)) (v (Fin.last (n + 1)))
    rw [ih]

/-- The exterior cup on the native product of curves agrees with the
ordered cup of pullbacks along the individual curve projections. -/
theorem curveProductMiddleClass_eq_orderedCup {n : ℕ} (C : Fin (n + 1) → Variety)
    (a : ∀ i, (C i).rationalCohomology 1) :
    curveProductMiddleClass C a = orderedDegreeOneCup (productOfCurves C) (n + 1)
      (fun i => pullback (curveFactorProjection C i) 1 (a i)) := by
  induction n with
  | zero =>
    rw [orderedCup_one]
    change a 0 = pullback (𝟙 (C 0).toOver) 1 (a 0)
    let F := Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) 1
    exact (ConcreteCategory.congr_hom (F.map_id (Opposite.op (C 0).toOver)) (a 0)).symm
  | succ n ih =>
    let X := C 0
    let Y := productOfCurves (fun i : Fin (n + 1) => C i.succ)
    let Z := nativeProduct X Y
    let u (i : Fin 1) : X.rationalCohomology 1 := a 0
    let w (i : Fin (n + 1)) : Y.rationalCohomology 1 :=
      pullback (curveFactorProjection (fun j => C j.succ) i) 1 (a i.succ)
    let e : 1 + (n + 1) = n + 2 := by omega
    let v : Fin (1 + (n + 1)) → Z.rationalCohomology 1 :=
      Fin.append (fun i => pullback (nativeProductFst X Y) 1 (u i))
        (fun i => pullback (nativeProductSnd X Y) 1 (w i))
    have hproj : (fun i : Fin (n + 2) => v (Fin.cast e.symm i)) =
        (fun i => pullback (curveFactorProjection C i) 1 (a i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h₀ : Fin.cast e.symm (0 : Fin (n + 2)) = Fin.castAdd (n + 1) (0 : Fin 1) :=
          Fin.ext rfl
        rw [h₀]
        exact Fin.append_left _ _ _
      · have hs : Fin.cast e.symm j.succ = Fin.natAdd 1 j := Fin.ext (by simp; omega)
        change v (Fin.cast e.symm j.succ) = pullback
          (nativeProductSnd X Y ≫ curveFactorProjection (fun i => C i.succ) j) 1 (a j.succ)
        rw [hs, show v (Fin.natAdd 1 j) = pullback (nativeProductSnd X Y) 1 (w j) from
          Fin.append_right _ _ _, pullback_comp_eval]
    have h := nativeExternalCup_orderedDegreeOneCup X Y 1 (n + 1) u w
    rw [orderedCup_one] at h
    change degreeCast Z e (nativeExternalCup X Y 1 (n + 1)
      (a 0 ⊗ₜ[ℚ] curveProductMiddleClass (fun i => C i.succ) (fun i => a i.succ))) = _
    rw [ih]
    change degreeCast Z e (nativeExternalCup X Y 1 (n + 1)
      (a 0 ⊗ₜ[ℚ] orderedDegreeOneCup Y (n + 1) w)) = _
    rw [← h]
    exact (orderedCup_cast Z e v).trans (congrArg (orderedDegreeOneCup Z (n + 2)) hproj)

/-- The multilinear fold is literally the five-factor cup used in
the Gysin support argument. -/
theorem orderedCupMultilinear_fiveFactorCup {P : Variety} (C : Fin 5 → Variety)
    (pr : ∀ i, P.toOver ⟶ (C i).toOver) (v : ∀ i, (C i).rationalCohomology 1) :
    (orderedCupMultilinear P 4).compLinearMap (fun i => pullback (pr i) 1) v =
      fiveFactorCup C pr v :=
  rfl

#print axioms orderedCupMultilinear_fiveFactorCup
#print axioms curveProductMiddleClass_eq_orderedCup

end

end Mumford.Betti
