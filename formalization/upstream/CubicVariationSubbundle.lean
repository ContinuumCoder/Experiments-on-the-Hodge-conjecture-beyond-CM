import MumfordUpstream.CubicCofiniteHodgeTransport

/-! The local frames supplied by a Hodge subbundle give the rank input
to the connected-open transport. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Filter Topology MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private def HasLocalComplexLinearFrames {S : Type*} [TopologicalSpace S] (V : S → Type*)
    [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)] : Prop :=
  ∀ s : S, ∃ k : ℕ, ∀ᶠ t : S in 𝓝 s, Nonempty (V t ≃ₗ[ℂ] (Fin k → ℂ))

/-- A locally trivial finite-dimensional linear family has locally
constant rank even when its fibres are different Lean types. -/
theorem locallyConstant_finrank_of_local_fibre_equiv
    {S : Type*} [TopologicalSpace S] (V : S → Type*)
    [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    (hV : HasLocalComplexLinearFrames V) :
    IsLocallyConstant (fun s => Module.finrank ℂ (V s)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  obtain ⟨k,hk⟩ := hV s
  obtain ⟨es⟩ := Filter.Eventually.self_of_nhds hk
  filter_upwards [hk] with t ht
  obtain ⟨et⟩ := ht
  exact et.finrank_eq.trans es.finrank_eq.symm

/-- Finite local frames of the negative part of the third Hodge
subbundle propagate the fixed-fiber vanishing to a cofinite set of the
original Gaussian parameter, after every positive power base change. -/
theorem exists_periodRestriction_cofinite_odd_type22_of_localFrames
    (d : MvPolynomial CubicBranchParameterIndex ℂ) (hd : d ≠ 0)
    (hGood : ∀ t : CubicBranchParameter, eval t d ≠ 0 → Function.Injective t.points ∧
      t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma))
    (H : ∀ q, Pure (cubicFamilyIntersectionCohomology q 4) 4)
    (F : ∀ q, ℤ → Submodule ℂ (ComplexCubicFamilyIH4 q))
    (hF : ∀ q (p r : ℕ), 3 ≤ p → (H q).piece p r ≤ F q 3)
    (hDeck : ∀ q (p r : ℕ) {x}, x ∈ (H q).piece p r →
      cubicFamilyIH4ComplexSign q x ∈ (H q).piece p r)
    (hFinite : ∀ q, FiniteDimensional ℂ ↥(F q 3 ⊓ cubicFamilyOddIH4 q))
    (hLocal : ∀ (q : CubicBranchParameter) (S : Set ℂ), IsOpen S →
      (∀ s ∈ S, let t := branchLineFromWitness q s
        Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma)) →
      HasLocalComplexLinearFrames (fun t : S => ↥(F (witnessLineCubicParameter q t.val) 3 ⊓
        cubicFamilyOddIH4 (witnessLineCubicParameter q t.val))))
    (hZero : F cubicWitnessPlaneParameter 3 ⊓ cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t →
      ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let u : CubicBranchParameter := Sum.elim t.points (fun _ => c ^ m)
        c ≠ 0 ∧ Function.Injective u.points ∧ u.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients u.rows u.gamma) = range (movingSectionAmbientPoint u.rows u.gamma) ∧
          ∀ x : cubicFamilyIntersectionCohomology u.toPlaneParameter 4,
            cubicFamilyIH4Sign u.toPlaneParameter x = -x → x ∈ (H u.toPlaneParameter).hodgeClasses 2 := by
  refine exists_periodRestriction_cofinite_odd_type22_of_jointOpen d hd H hGood (fun t ht => ?_)
  refine branchAbsolute_odd_type22_of_witnessLineRanks d hGood H F hF hDeck hFinite (fun q S hS hC => ?_)
    hZero t ht
  exact locallyConstant_finrank_of_local_fibre_equiv
    (fun t : S => ↥(F (witnessLineCubicParameter q t.val) 3 ⊓ cubicFamilyOddIH4 (witnessLineCubicParameter q t.val)))
    (hLocal q S hS hC)

#print axioms locallyConstant_finrank_of_local_fibre_equiv
#print axioms exists_periodRestriction_cofinite_odd_type22_of_localFrames

end
end MumfordUpstream.CubicAmbientTopology
