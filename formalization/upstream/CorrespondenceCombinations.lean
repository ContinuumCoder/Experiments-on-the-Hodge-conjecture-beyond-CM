import MumfordUpstream.GeometricCorrespondences
import OAI.AlgebraicGeometry.ComplexMultiplication.HomBaseChange
import OAI.AlgebraicGeometry.Cycles.Functoriality.SupportClass

/-! # Correspondence operations with coefficients in a splitting field

The classes on the source and the kernels may have coefficients in the
field that splits the endomorphism action. The elementary operations on
these classes still produce finite combinations of genuine cycles. This
allows the ten pairings in Example 4.1 to be multiplied and transported
before taking the normalized trace back to rational coefficients.
-/

namespace Mumford.GeometricCorrespondences

noncomputable section

open CategoryTheory AlgebraicGeometry OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open scoped TensorProduct

variable (K : Type*) [Field K] [Algebra ℚ K]

def coefficientCycleClasses (X : Variety) (p : ℕ) :
    Submodule K (K ⊗[ℚ] X.rationalCohomology (p + p)) :=
  LinearMap.range ((X.rationalCycleClass p).baseChange K)

theorem rational_map_baseChange_preserves_cycles {X Y : Variety} {p q : ℕ}
    (f : X.rationalCohomology (p + p) →ₗ[ℚ] Y.rationalCohomology (q + q))
    (hf : ∀ a ∈ X.geometricAlgebraicClasses p, f a ∈ Y.geometricAlgebraicClasses q)
    (a : K ⊗[ℚ] X.rationalCohomology (p + p)) (ha : a ∈ coefficientCycleClasses K X p) :
    f.baseChange K a ∈ coefficientCycleClasses K Y q := by
  obtain ⟨z, rfl⟩ := ha
  induction z using TensorProduct.inductionOn with
  | tmul r z =>
    have hz : X.rationalCycleClass p z ∈ X.geometricAlgebraicClasses p := by
      rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
      exact ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hf _ hz
    refine ⟨r ⊗ₜ[ℚ] w, ?_⟩
    simpa only [LinearMap.baseChange_tmul,
      CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric] using
      congrArg (fun x => r ⊗ₜ[ℚ] x) hw
  | add a b ha hb =>
    simpa only [map_add] using (coefficientCycleClasses K Y q).add_mem ha hb

def coefficientCup (X : Variety) (p q : ℕ) :
    (K ⊗[ℚ] X.rationalCohomology (p + p)) →ₗ[K]
      (K ⊗[ℚ] X.rationalCohomology (q + q)) →ₗ[K]
      (K ⊗[ℚ] X.rationalCohomology ((p + q) + (p + q))) :=
  (ComplexMultiplication.HomBaseChange.CM.homBaseChange K _ _).comp ((evenCup X p q).baseChange K)

@[simp] theorem coefficientCup_tmul (X : Variety) (p q : ℕ)
    (a b : K) (x : X.rationalCohomology (p + p)) (y : X.rationalCohomology (q + q)) :
    coefficientCup K X p q (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y) = (a * b) ⊗ₜ[ℚ] evenCup X p q x y := by
  simp [coefficientCup, ComplexMultiplication.HomBaseChange.CM.homBaseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul]

theorem coefficientCup_preserves_cycles (X : Variety) (p q : ℕ)
    (a : K ⊗[ℚ] X.rationalCohomology (p + p)) (b : K ⊗[ℚ] X.rationalCohomology (q + q))
    (ha : a ∈ coefficientCycleClasses K X p) (hb : b ∈ coefficientCycleClasses K X q) :
    coefficientCup K X p q a b ∈ coefficientCycleClasses K X (p + q) := by
  obtain ⟨za, rfl⟩ := ha
  obtain ⟨zb, rfl⟩ := hb
  induction za using TensorProduct.inductionOn with
  | add a b ha hb =>
    simpa only [map_add, LinearMap.add_apply] using (coefficientCycleClasses K X (p + q)).add_mem ha hb
  | tmul a za =>
    induction zb using TensorProduct.inductionOn with
    | add a b ha hb =>
      simpa only [map_add] using (coefficientCycleClasses K X (p + q)).add_mem ha hb
    | tmul b zb =>
      have hz := evenCup_preserves_algebraic X p q (X.geometricCycleClassMap p za)
        (X.geometricCycleClassMap q zb) ⟨za, rfl⟩ ⟨zb, rfl⟩
      obtain ⟨z, hz⟩ := hz
      refine ⟨(a * b) ⊗ₜ[ℚ] z, ?_⟩
      simpa only [LinearMap.baseChange_tmul, coefficientCup_tmul,
        CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric] using
        congrArg (fun c => (a * b) ⊗ₜ[ℚ] c) hz

namespace Correspondence

variable {X Y : Variety} {p q : ℕ}

/-- The action with an arbitrary splitting-field cycle as kernel on the
product underlying `Γ`. -/
def actionWithCoefficients (Γ : Correspondence X Y p q)
    (z : K ⊗[ℚ] RationalDimensionCycle Γ.product Γ.codimension) :
    (K ⊗[ℚ] X.rationalCohomology (p + p)) →ₗ[K] K ⊗[ℚ] Y.rationalCohomology (q + q) :=
  ((Cycles.Functoriality.UnitCap.cohomologyPushforward Γ.second Γ.proper
      (Γ.codimension + p) q Γ.degreeEquation).baseChange K).comp
    ((coefficientCup K Γ.product Γ.codimension p
      ((Γ.product.rationalCycleClass Γ.codimension).baseChange K z)).comp
        ((evenPullback Γ.first p).baseChange K))

theorem actionWithCoefficients_preserves_cycles (Γ : Correspondence X Y p q)
    (z : K ⊗[ℚ] RationalDimensionCycle Γ.product Γ.codimension)
    (a : K ⊗[ℚ] X.rationalCohomology (p + p)) (ha : a ∈ coefficientCycleClasses K X p) :
    Γ.actionWithCoefficients K z a ∈ coefficientCycleClasses K Y q := by
  unfold actionWithCoefficients
  apply rational_map_baseChange_preserves_cycles K _
  · intro a ha
    apply CycleOperations.CM.Construction.rational_pushforward_algebraic
      Cycles.Functoriality.DimensionPreserving.Construction.cycleClass_proper_pushforward
    exact ha
  · apply coefficientCup_preserves_cycles K Γ.product Γ.codimension p _ _ ⟨z, rfl⟩
    exact rational_map_baseChange_preserves_cycles K _ (evenPullback_preserves_algebraic Γ.first p) _ ha

/-- Extension of the geometric push-cup-pull action to splitting-field
coefficients preserves cycle classes. -/
theorem action_baseChange_preserves_cycles (Γ : Correspondence X Y p q)
    (a : K ⊗[ℚ] X.rationalCohomology (p + p)) (ha : a ∈ coefficientCycleClasses K X p) :
    Γ.action.baseChange K a ∈ coefficientCycleClasses K Y q :=
  rational_map_baseChange_preserves_cycles K Γ.action Γ.action_preserves_algebraic a ha

end Correspondence

/-- A specified ordered cup product of divisor classes, viewed in its actual
rational Betti degree after extending the coefficient field. -/
def divisorCup (X : Variety) : (n : ℕ) →
    (Fin n → K ⊗[ℚ] X.rationalCohomology 2) → K ⊗[ℚ] X.rationalCohomology (n + n)
  | 0, _ => (1 : K) ⊗ₜ[ℚ] Cycles.Functoriality.UnitCap.cohomologyUnit X
  | n + 1, a => coefficientCup K X n 1 (divisorCup X n (Fin.init a)) (a (Fin.last n))

theorem divisorCup_preserves_cycles (X : Variety) (n : ℕ)
    (a : Fin n → K ⊗[ℚ] X.rationalCohomology 2) (ha : ∀ j, a j ∈ coefficientCycleClasses K X 1) :
    divisorCup K X n a ∈ coefficientCycleClasses K X n := by
  induction n with
  | zero =>
    refine ⟨(1 : K) ⊗ₜ[ℚ] Finsupp.single (Cycles.Functoriality.Support.Construction.fullCycleSupport X) 1, ?_⟩
    simp only [divisorCup, LinearMap.baseChange_tmul,
      CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric,
      Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.geometricCycleClassMap_single,
      one_smul, Cycles.Functoriality.SupportClass.Construction.fullCycleSupport_geometricCycleClass]
  | succ n ih =>
    exact coefficientCup_preserves_cycles K X n 1 _ _ (ih _ fun j => ha j.castSucc) (ha (Fin.last n))

end

#print axioms coefficientCup_preserves_cycles
#print axioms Correspondence.actionWithCoefficients_preserves_cycles
#print axioms Correspondence.action_baseChange_preserves_cycles
#print axioms divisorCup_preserves_cycles

end Mumford.GeometricCorrespondences
