import OAI.AlgebraicGeometry.ComplexMultiplication.Reference.GeometricAlgebraicity

/-! # The pinned CM theorem applied to a rank-one field-product model -/

namespace Mumford.CMProductReplay

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication
open CMAbelianVariety.CM WeightOne.CM

noncomputable section

/-- A Hodge-preserving regular CM field-product action on actual rational
degree-one cohomology meets the hypothesis of the pinned CM theorem. -/
theorem hasCMH1_of_fieldProduct {n : ℕ} (K : Fin n → Type) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] [∀ i, NumberField.IsCMField (K i)] (A : AbelianVariety)
    (H : WeightOneHodgeStructure (A.variety.rationalCohomology 1))
    (hh : H.holomorphic = A.h1Holomorphic) (ha : H.antiholomorphic = A.h1Antiholomorphic)
    (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ] (∀ i, K i))
    (h : ∀ a, IsHodgeMap H H (Definitions.diagonalAction K e a)) : A.HasCMH1 :=
  ⟨H, hh, ha, ⟨Reference.CMDecomposition.cmProductDecomposition K e H h⟩⟩

/-- Ordinary Hodge classes on the actual abelian variety are rational
cycle classes once its Hodge-preserving field-product model is given. -/
theorem cycle_of_fieldProduct {n : ℕ} (K : Fin n → Type) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] [∀ i, NumberField.IsCMField (K i)] (A : AbelianVariety)
    (H : WeightOneHodgeStructure (A.variety.rationalCohomology 1))
    (hh : H.holomorphic = A.h1Holomorphic) (ha : H.antiholomorphic = A.h1Antiholomorphic)
    (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ] (∀ i, K i))
    (h : ∀ a, IsHodgeMap H H (Definitions.diagonalAction K e a))
    (p : ℕ) (a : A.variety.rationalCohomology (p+p)) (hClass : A.variety.IsRationalHodgeClass p a) :
    ∃ z : RationalDimensionCycle A.variety p, A.variety.rationalCycleClass p z = a := by
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
  apply (A.variety.mem_geometricAlgebraicClasses_iff p a).mp
  by_contra hn
  have hp := (A.variety.rationalHodgeClass_not_geometric_algebraic_bounds p a ⟨hClass, hn⟩).2
  have he := HodgeConjecture.CMReduction.Core.cm_hodge A (hasCMH1_of_fieldProduct K A H hh ha e h) p hp
  apply hn
  rw [he]
  exact (A.variety.mem_rationalHodgeClasses p a).mpr hClass

#print axioms hasCMH1_of_fieldProduct
#print axioms cycle_of_fieldProduct

end

end Mumford.CMProductReplay
