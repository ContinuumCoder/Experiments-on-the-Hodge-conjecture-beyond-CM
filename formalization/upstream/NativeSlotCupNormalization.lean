import MumfordUpstream.NativeAuxiliarySlotIndependence
import MumfordUpstream.FourSlotHalfGrouping

/-! # The native product words use the same Betti cup order as support transfer -/

namespace Mumford.AbelianProducts

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.GeometricCorrespondences
open Mumford.Betti (pullback)
open Mumford.AllPowersPairings (auxiliarySlotCup auxiliarySlotCup_eq_fiveFactorCup)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable (K : Type*) [Field K] [Algebra ℚ K]

private theorem oneCup (X : Variety) (v : Fin 1 → X.rationalCohomology 1) :
    orderedDegreeOneCup X 1 v = v 0 := by
  change singularCohomologyCup (TopCat.of X.analyticSpace) 0 1
    (Cycles.Functoriality.UnitCap.cohomologyUnit X) (v 0) = v 0
  exact cohomologyCupUnit_cup (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (v 0)

private theorem pullback_comp {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (n : ℕ) : pullback (f ≫ g) n = (pullback f n).comp (pullback g n) := by
  have h := (Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) n).map_comp g.op f.op
  exact congrArg ModuleCat.Hom.hom h

private theorem pullback_id (X : Variety) (n : ℕ) : pullback (𝟙 X.toOver) n = LinearMap.id := by
  change (Cohomology.Singular.Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
    (Mumford.Betti.pointsMap (𝟙 X.toOver)) n).hom = _
  rw [show Mumford.Betti.pointsMap (𝟙 X.toOver) = 𝟙 (TopCat.of X.analyticSpace) from
    CategoryTheory.Functor.map_id _ _, Cohomology.Singular.Functor.singularCohomologyPullback_id]
  rfl

private theorem cup_cast (X : Variety) {m n : ℕ} (e : m = n) (v : Fin m → X.rationalCohomology 1) :
    degreeCast X e (orderedDegreeOneCup X m v) = orderedDegreeOneCup X n (fun i => v (Fin.cast e.symm i)) := by
  cases e
  rfl

/-- On rational factors, the right-associated native exterior products
are exactly the cup of the ordered pullbacks used in the support calculation. -/
theorem nativeH1ProductClass_on_rational : ∀ (n : ℕ) (A : Fin (n + 1) → AbelianVariety)
    (v : ∀ i, (A i).variety.rationalCohomology 1),
    nativeH1ProductClass K n A (fun i => (1 : K) ⊗ₜ[ℚ] v i) =
      (1 : K) ⊗ₜ[ℚ] orderedDegreeOneCup (finiteProduct n A).variety (n + 1)
        (fun i => pullback (factorProjection n A i) 1 (v i))
  | 0, A, v => by
    rw [nativeH1ProductClass, oneCup]
    change _ = (1 : K) ⊗ₜ[ℚ] pullback (𝟙 (A 0).toOver) 1 (v 0)
    rw [pullback_id, LinearMap.id_apply]
  | n + 1, A, v => by
    let X := (A 0).variety
    let Y := (finiteProduct n fun i => A i.succ).variety
    let Z := nativeProduct X Y
    let u (j : Fin 1) : X.rationalCohomology 1 := v 0
    let w (j : Fin (n + 1)) : Y.rationalCohomology 1 :=
      pullback (factorProjection n (fun i => A i.succ) j) 1 (v j.succ)
    let e : 1 + (n + 1) = n + 2 := by omega
    let W : Fin (1 + (n + 1)) → Z.rationalCohomology 1 :=
      Fin.append (fun j => pullback (nativeProductFst X Y) 1 (u j))
        (fun j => pullback (nativeProductSnd X Y) 1 (w j))
    have hproj : (fun j : Fin (n + 2) => W (Fin.cast e.symm j)) =
        fun j => pullback (factorProjection (n + 1) A j) 1 (v j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · have h₀ : Fin.cast e.symm (0 : Fin (n + 2)) = Fin.castAdd (n + 1) (0 : Fin 1) := Fin.ext rfl
        rw [h₀]
        exact Fin.append_left _ _ _
      · have hs : Fin.cast e.symm j.succ = Fin.natAdd 1 j := Fin.ext (by simp; omega)
        change W (Fin.cast e.symm j.succ) = pullback
          (nativeProductSnd X Y ≫ factorProjection n (fun i => A i.succ) j) 1 (v j.succ)
        rw [hs, show W (Fin.natAdd 1 j) = pullback (nativeProductSnd X Y) 1 (w j) from Fin.append_right _ _ _,
          pullback_comp]
        rfl
    change ((degreeCast Z e).baseChange K)
      (coefficientNativeExternalCup K X Y 1 (n + 1) (1 ⊗ₜ[ℚ] v 0)
        (nativeH1ProductClass K n (fun i => A i.succ) (fun i => (1 : K) ⊗ₜ[ℚ] v i.succ))) = _
    rw [nativeH1ProductClass_on_rational n, coefficientNativeExternalCup_tmul, one_mul, LinearMap.baseChange_tmul]
    apply congrArg (fun z => (1 : K) ⊗ₜ[ℚ] z)
    have h := nativeExternalCup_orderedDegreeOneCup X Y 1 (n + 1) u w
    rw [oneCup] at h
    change degreeCast Z e (nativeExternalCup X Y 1 (n + 1) (v 0 ⊗ₜ[ℚ] orderedDegreeOneCup Y (n + 1) w)) = _
    rw [← h]
    exact (cup_cast Z e W).trans (congrArg (orderedDegreeOneCup Z (n + 2)) hproj)

/-- For the actual auxiliary product, the native selected words on rational
classes are the very same five-factor cups used in the geometric proof. -/
theorem nativeAuxiliaryWord_on_rational (B E : AbelianVariety)
    (v : ∀ j, (auxiliaryFactor B E j).variety.rationalCohomology 1) :
    nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => (1 : K) ⊗ₜ[ℚ] v j) =
      (1 : K) ⊗ₜ[ℚ] Mumford.Betti.fiveFactorCup (fun j => (auxiliaryFactor B E j).variety)
        (factorProjection 4 (auxiliaryFactor B E)) v := by
  refine (nativeH1ProductClass_on_rational K 4 (auxiliaryFactor B E) v).trans ?_
  exact congrArg (fun z => (1 : K) ⊗ₜ[ℚ] z) (auxiliarySlotCup_eq_fiveFactorCup B E v)

#print axioms nativeH1ProductClass_on_rational
#print axioms nativeAuxiliaryWord_on_rational

end

end Mumford.AbelianProducts
