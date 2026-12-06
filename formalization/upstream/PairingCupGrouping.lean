import MumfordUpstream.PairingTensorDecomposables
import MumfordUpstream.ActualExteriorPowers

/-! # Grouping the marked cup factors by normalized-cube slot -/

namespace Mumford.GeometricCorrespondences

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.ExternalCupKoszul Mumford.Betti
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private theorem init_append {V : Type*} {m n : ℕ} (u : Fin m → V) (v : Fin (n + 1) → V) :
    Fin.init (n := m + n) (α := fun _ => V) (Fin.append (m := m) (n := n + 1) u v) =
      Fin.append (m := m) (n := n) u (Fin.init (α := fun _ => V) v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · change Fin.append u v ((Fin.castAdd n i).castSucc) = Fin.append u (Fin.init v) (Fin.castAdd n i)
    rw [Fin.castSucc_castAdd, Fin.append_left, Fin.append_left]
  · change Fin.append u v ((Fin.natAdd m i).castSucc) = Fin.append u (Fin.init v) (Fin.natAdd m i)
    rw [show (Fin.natAdd m i).castSucc = Fin.natAdd m i.castSucc from rfl, Fin.append_right, Fin.append_right]
    rfl

private theorem last_append {V : Type*} {m n : ℕ} (u : Fin m → V) (v : Fin (n + 1) → V) :
    Fin.append u v (Fin.last (m + n)) = v (Fin.last n) := by
  have h : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := Fin.ext rfl
  rw [h, Fin.append_right]

/-- The native rational cup of a concatenation is the ordinary product
of its two ordered blocks. -/
theorem orderedDegreeOneCup_append (X : Variety) (m n : ℕ)
    (u : Fin m → X.rationalCohomology 1) (v : Fin n → X.rationalCohomology 1) :
    orderedDegreeOneCup X (m + n) (Fin.append u v) =
      singularCohomologyCup (TopCat.of X.analyticSpace) m n
        (orderedDegreeOneCup X m u) (orderedDegreeOneCup X n v) := by
  induction n with
  | zero =>
    have h : Fin.append u v = u := by
      funext i
      exact Fin.append_left u v i
    rw [h, orderedDegreeOneCup]
    exact (cohomologyCup_cupUnit (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (orderedDegreeOneCup X m u)).symm
  | succ n ih =>
    let w : Fin (m + n + 1) → X.rationalCohomology 1 := Fin.append (m := m) (n := n + 1) u v
    have hw : orderedDegreeOneCup X (m + (n + 1)) w =
        singularCohomologyCup (TopCat.of X.analyticSpace) (m + n) 1
          (orderedDegreeOneCup X (m + n) (Fin.init (n := m + n) w)) (w (Fin.last (m + n))) := rfl
    refine hw.trans ?_
    have hInit : Fin.init (n := m + n) w = Fin.append u (Fin.init v) := init_append u v
    have hLast : w (Fin.last (m + n)) = v (Fin.last n) := last_append u v
    rw [hInit, hLast, ih]
    have hcast (x : X.rationalCohomology ((m + n) + 1)) :
        cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (ModuleCat.of ℚ ℚ)
          (Nat.add_assoc m n 1) x = x := rfl
    simpa only [orderedDegreeOneCup, hcast] using
      cohomologyCup_assoc (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (p := m) (q := n) (r := 1)
        (orderedDegreeOneCup X m u) (orderedDegreeOneCup X n (Fin.init v)) (v (Fin.last n))

/-- Pullback of every component of the ordered native cup is functorial. -/
theorem orderedDegreeOneCup_pullback {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (n : ℕ) (v : Fin n → Y.rationalCohomology 1) :
    pullback f n (orderedDegreeOneCup Y n v) = orderedDegreeOneCup X n (fun i => pullback f 1 (v i)) := by
  induction n with
  | zero => exact pullback_cupUnit f
  | succ n ih =>
    change Cohomology.Singular.Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap f) (n + 1)
      (singularCohomologyCup (TopCat.of Y.analyticSpace) n 1 (orderedDegreeOneCup Y n (Fin.init v)) (v (Fin.last n))) = _
    rw [Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback]
    change singularCohomologyCup (TopCat.of X.analyticSpace) n 1
      (pullback f n (orderedDegreeOneCup Y n (Fin.init v))) (pullback f 1 (v (Fin.last n))) = _
    rw [ih]
    rfl

/-- The ordered rational cup agrees with the abelian exterior comparison's
cup of degree-one Betti classes. -/
theorem orderedDegreeOneCup_abelian (A : AbelianVariety) (n : ℕ)
    (w : Fin n → A.variety.rationalCohomology 1) :
    orderedDegreeOneCup A.variety n w = A.rationalH1Cup n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change singularCohomologyCup (TopCat.of A.variety.analyticSpace) n 1
        (orderedDegreeOneCup A.variety n (Fin.init w)) (w (Fin.last n)) =
      singularCohomologyCup (TopCat.of A.variety.analyticSpace) n 1 (A.rationalH1Cup n (Fin.init w)) (w (Fin.last n))
    rw [ih]

/-- On a true abelian variety, reshuffling odd cup factors has exactly the permutation sign. -/
theorem orderedDegreeOneCup_permutation (A : AbelianVariety) {H : HodgeOne A}
    (C : CupComparison A H) (n : ℕ) (v : Fin n → A.variety.rationalCohomology 1)
    (π : Equiv.Perm (Fin n)) :
    orderedDegreeOneCup A.variety n (v ∘ π) = π.sign • orderedDegreeOneCup A.variety n v := by
  have h := (exteriorPower.ιMulti ℚ n (M := A.variety.rationalCohomology 1)).map_perm v π
  simp only [orderedDegreeOneCup_abelian, ← C.wedge, h, Units.smul_def, map_zsmul]

/-- The two groups of pulled-back odd factors give their genuine exterior cup. -/
theorem nativeExternalCup_orderedDegreeOneCup (X Y : Variety) (m n : ℕ)
    (u : Fin m → X.rationalCohomology 1) (v : Fin n → Y.rationalCohomology 1) :
    orderedDegreeOneCup (nativeProduct X Y) (m + n)
      (Fin.append (fun i => pullback (nativeProductFst X Y) 1 (u i))
        (fun i => pullback (nativeProductSnd X Y) 1 (v i))) =
    nativeExternalCup X Y m n (orderedDegreeOneCup X m u ⊗ₜ[ℚ] orderedDegreeOneCup Y n v) := by
  rw [orderedDegreeOneCup_append, ← orderedDegreeOneCup_pullback (nativeProductFst X Y),
    ← orderedDegreeOneCup_pullback (nativeProductSnd X Y)]
  rfl

#print axioms orderedDegreeOneCup_append
#print axioms orderedDegreeOneCup_permutation
#print axioms nativeExternalCup_orderedDegreeOneCup

end

end Mumford.GeometricCorrespondences
