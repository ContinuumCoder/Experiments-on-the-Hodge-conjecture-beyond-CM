import Mumford.PowerTensorCoordinates
import MumfordUpstream.ActualExteriorPowers
import MumfordUpstream.AllPowersPairings
import MumfordUpstream.HodgeClosureBaseChange

/-! # The ordinary Hodge reduction for actual powers

The tensor lift and its return to cohomology are supplied by the actual
exterior-cohomology comparison. Invariance under the specified diagonal
action on first cohomology gives exactly the balanced invariant matrices.
The remaining inputs are the Mumford Hodge group comparison and the class
of the correspondence transporting each of the matching divisors.
-/

namespace Mumford.AbelianPowerHodge

noncomputable section

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.AbelianProducts Mumford.AllPowersPairings
open Mumford.BalancedInvariants Mumford.SlotInvariants Mumford.TensorHodgeReduction
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.ExteriorSquare Mumford.ExteriorTensor Mumford.PowerTensorCoordinates
open scoped TensorProduct

abbrev abelianPower (A : AbelianVariety) (r : ℕ) := finiteProduct r fun _ => A

/-- The exterior comparison in degree zero identifies its sole wedge
basis vector with the actual full-support cycle class. -/
theorem degree_zero_cycle (X : AbelianVariety) {H : HodgeOne X} (C : CupComparison X H)
    {ι : Type*} [LinearOrder ι] (b : Basis ι ℚ (X.variety.rationalCohomology 1))
    (a : X.variety.rationalCohomology 0) :
    ∃ z : RationalDimensionCycle X.variety 0, X.variety.rationalCycleClass 0 z = a := by
  classical
  let u : Set.powersetCard ι 0 := ⟨∅, rfl⟩
  let B := b.exteriorPower 0
  let w := (C.rational 0).symm a
  let c := B.repr w u
  have he (s : Set.powersetCard ι 0) : s = u := Subtype.ext (Finset.card_eq_zero.mp s.property)
  have hw : w = c • B u := by
    apply B.repr.injective
    ext s
    rw [he s]
    simp [c]
  have hu : C.rational 0 (B u) = Cycles.Functoriality.UnitCap.cohomologyUnit X.variety := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, C.wedge]
    rfl
  have hc : c • Cycles.Functoriality.UnitCap.cohomologyUnit X.variety = a := by
    have h := congrArg (C.rational 0) hw
    simpa only [w, LinearEquiv.apply_symm_apply, map_smul, hu] using h.symm
  refine ⟨Finsupp.single (Cycles.Functoriality.Support.Construction.fullCycleSupport X.variety) c, ?_⟩
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric,
    Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.geometricCycleClassMap_single,
    Cycles.Functoriality.SupportClass.Construction.fullCycleSupport_geometricCycleClass]
  exact hc

def returnToBetti {K ι : Type*} [Field K] [Algebra ℚ K] [LinearOrder ι]
    {X : AbelianVariety} {H : HodgeOne X} (C : CupComparison X H) (p r : ℕ)
    (b₀ : Basis ι ℚ (X.variety.rationalCohomology 1))
    (b : Basis (Fin (r + 1) × PowerTensorCoordinates.FactorWord) K (extendedH1 K X)) :
    (SlotFactors (Fin (r + 1)) p → BalancedForm K p) →ₗ[K]
      K ⊗[ℚ] X.variety.rationalCohomology (p + p) :=
  (toCohomology C (p + p) b₀).comp (balancedCoordinates p b).symm.toLinearMap

set_option maxRecDepth 4096 in
/-- The cycle statement for a genuine positive power of `A`. Its tensor
lift, reconstruction, and invariant-form identification are derived from
the native Betti comparison and the specified degree-one action. -/
theorem ordinary_hodge_on_power_of_split_action
    (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (A B E : AbelianVariety) (r n : ℕ) {ι : Type*} [LinearOrder ι]
    {H : HodgeOne (abelianPower A r)} (C : CupComparison (abelianPower A r) H)
    (b₀ : Basis ι ℚ ((abelianPower A r).variety.rationalCohomology 1))
    (b : Basis (Fin (r + 1) × PowerTensorCoordinates.FactorWord) K (extendedH1 K (abelianPower A r)))
    (fixed : ∀ a, (powerVariety A r).IsRationalHodgeClass (n + 1) a →
      ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
        cohomologyAction C ((n + 1) + (n + 1)) b₀ (factorwiseAction b M) ((1 : K) ⊗ₜ[ℚ] a) =
          (1 : K) ⊗ₜ[ℚ] a)
    (D : SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      Correspondence (pairingSource B E n).variety (powerVariety A r) (5 * (n + 1)) (n + 1))
    (kernel : ∀ i σ, K ⊗[ℚ] RationalDimensionCycle (Γ i σ).product (Γ i σ).codimension)
    (identifies : ∀ i σ, (Γ i σ).actionWithCoefficients K (kernel i σ)
      (pairingClass K B E n σ (D i σ)) = returnToBetti C (n + 1) r b₀ b (Pi.single i (pairingMatrix σ))) :
    ∀ a, (powerVariety A r).IsRationalHodgeClass (n + 1) a →
      ∃ z : RationalDimensionCycle (powerVariety A r) (n + 1),
        (powerVariety A r).rationalCycleClass (n + 1) z = a := by
  let p := n + 1
  let lift := (balancedCoordinates p b).toLinearMap.comp (liftCohomology C (p + p) b₀)
  refine ordinary_hodge_on_power_in_positive_degree K B E A r n (SlotFactors (Fin (r + 1)) p)
    lift (returnToBetti C p r b₀ b) ?_ ?_ D Γ kernel ?_
  · intro a _
    change toCohomology C (p + p) b₀ ((balancedCoordinates p b).symm
      (balancedCoordinates p b (liftCohomology C (p + p) b₀ ((1 : K) ⊗ₜ[ℚ] a)))) = _
    rw [LinearEquiv.symm_apply_apply, toCohomology_liftCohomology]
  · intro a ha i M hM
    let z := liftCohomology C (p + p) b₀ ((1 : K) ⊗ₜ[ℚ] a)
    have hz (M' : Fin 3 → Matrix (Fin 2) (Fin 2) K) (hm : ∀ l, (M' l).det = 1) :
        PiTensorProduct.map (fun _ : Fin (p + p) => factorwiseAction b M') z = z := by
      have h := liftCohomology_equivariant C (p + p) b₀ (factorwiseAction b M') ((1 : K) ⊗ₜ[ℚ] a)
      rw [fixed a ha M' hm] at h
      exact h.symm
    exact balancedCoordinates_fixed p b z hz i M hM
  · exact identifies

set_option maxRecDepth 4096 in
/-- The positive-degree cycle construction from the degree-one Mumford
comparison. Here the group input is membership of the split action in
the rational closure of the Hodge circle on the actual power. -/
theorem ordinary_hodge_on_power_of_hodge_closure
    (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (e : K →ₐ[ℚ] ℂ)
    (A B E : AbelianVariety) (r n : ℕ) {ι : Type*} [LinearOrder ι] [Fintype ι]
    {H : HodgeOne (abelianPower A r)} (C : CupComparison (abelianPower A r) H)
    (b₀ : Basis ι ℚ ((abelianPower A r).variety.rationalCohomology 1))
    (b : Basis (Fin (r + 1) × PowerTensorCoordinates.FactorWord) K (extendedH1 K (abelianPower A r)))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : Module.End ℂ (extendedH1 ℂ (abelianPower A r)),
        (∀ x, HodgeCircle.extendCoefficients e _ (factorwiseAction b M x) =
          S (HodgeCircle.extendCoefficients e _ x)) ∧
        HodgeCircle.endomorphismMatrix (b₀.baseChange ℂ) S ∈
          HodgeCircle.rationalClosure (HodgeCircle.circleMatrices H b₀))
    (D : SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      Correspondence (pairingSource B E n).variety (powerVariety A r) (5 * (n + 1)) (n + 1))
    (kernel : ∀ i σ, K ⊗[ℚ] RationalDimensionCycle (Γ i σ).product (Γ i σ).codimension)
    (identifies : ∀ i σ, (Γ i σ).actionWithCoefficients K (kernel i σ)
      (pairingClass K B E n σ (D i σ)) = returnToBetti C (n + 1) r b₀ b (Pi.single i (pairingMatrix σ))) :
    ∀ a, (powerVariety A r).IsRationalHodgeClass (n + 1) a →
      ∃ z : RationalDimensionCycle (powerVariety A r) (n + 1),
        (powerVariety A r).rationalCycleClass (n + 1) z = a := by
  apply ordinary_hodge_on_power_of_split_action K A B E r n C b₀ b _ D Γ kernel identifies
  intro a ha M hM
  obtain ⟨S, hS, hclosure⟩ := hgroup M hM
  exact HodgeCircle.splitAction_fixes_hodge_of_closure C b₀ e (factorwiseAction b M) S hS hclosure (n + 1) a ha

set_option maxRecDepth 4096 in
/-- The ordinary cycle construction using the actual rational algebraic Hodge
group on the power, with the geometric pairing comparison specified. -/
theorem ordinary_hodge_on_power_of_algebraic_hodge_group
    (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (e : K →ₐ[ℚ] ℂ)
    (A B E : AbelianVariety) (r n : ℕ) {ι : Type*} [LinearOrder ι] [Fintype ι]
    {H : HodgeOne (abelianPower A r)} (C : CupComparison (abelianPower A r) H)
    (b₀ : Basis ι ℚ ((abelianPower A r).variety.rationalCohomology 1))
    (b : Basis (Fin (r + 1) × PowerTensorCoordinates.FactorWord) K (extendedH1 K (abelianPower A r)))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ (abelianPower A r) ≃ₗ[ℂ] extendedH1 ℂ (abelianPower A r),
        (∀ x, HodgeCircle.extendCoefficients e _ (factorwiseAction b M x) =
          S (HodgeCircle.extendCoefficients e _ x)) ∧ S ∈ HodgeCircle.rationalAlgebraicHodgeGroup H b₀)
    (D : SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      Correspondence (pairingSource B E n).variety (powerVariety A r) (5 * (n + 1)) (n + 1))
    (kernel : ∀ i σ, K ⊗[ℚ] RationalDimensionCycle (Γ i σ).product (Γ i σ).codimension)
    (identifies : ∀ i σ, (Γ i σ).actionWithCoefficients K (kernel i σ)
      (pairingClass K B E n σ (D i σ)) = returnToBetti C (n + 1) r b₀ b (Pi.single i (pairingMatrix σ))) :
    ∀ a, (powerVariety A r).IsRationalHodgeClass (n + 1) a →
      ∃ z : RationalDimensionCycle (powerVariety A r) (n + 1),
        (powerVariety A r).rationalCycleClass (n + 1) z = a := by
  apply ordinary_hodge_on_power_of_split_action K A B E r n C b₀ b _ D Γ kernel identifies
  intro a ha M hM
  obtain ⟨S, hS, hclosure⟩ := hgroup M hM
  exact HodgeCircle.splitAction_fixes_hodge_of_algebraic_group C b₀ e (factorwiseAction b M)
    S hS hclosure (n + 1) a ha

end

#print axioms ordinary_hodge_on_power_of_split_action
#print axioms ordinary_hodge_on_power_of_hodge_closure
#print axioms ordinary_hodge_on_power_of_algebraic_hodge_group
#print axioms degree_zero_cycle

end Mumford.AbelianPowerHodge
