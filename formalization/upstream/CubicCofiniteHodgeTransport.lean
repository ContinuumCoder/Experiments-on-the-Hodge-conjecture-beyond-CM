import MumfordUpstream.CubicCofinitePeriodRestriction
import MumfordUpstream.CubicWitnessBranchLines
import MumfordUpstream.CubicVariationRank

/-! Carry the odd Hodge filtration along the connected certified lines,
then through the actual finite deletions in the Gaussian parameter. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

abbrev witnessLineCubicParameter (q : CubicBranchParameter) (s : ℂ) : CubicPlaneParameter :=
  (branchLineFromWitness q s).toPlaneParameter

/-- Transfer of a zero odd third filtration on the actual reference
fiber to the joint open. The variation input is just the locally
constant rank of the odd Hodge subbundle on the tested lines. -/
theorem branchAbsolute_odd_type22_of_witnessLineRanks
    (d : MvPolynomial CubicBranchParameterIndex ℂ)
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
      IsLocallyConstant fun s : S => Module.finrank ℂ
        ↥(F (witnessLineCubicParameter q s.val) 3 ⊓ cubicFamilyOddIH4 (witnessLineCubicParameter q s.val)))
    (hZero : F cubicWitnessPlaneParameter 3 ⊓ cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥)
    (q : CubicBranchParameter) (hq : eval q d ≠ 0)
    (x : cubicFamilyIntersectionCohomology q.toPlaneParameter 4)
    (hx : cubicFamilyIH4Sign q.toPlaneParameter x = -x) : x ∈ (H q.toPlaneParameter).hodgeClasses 2 := by
  obtain ⟨bad, hfin, h0, h1, hConn, hIn⟩ := branchLine_has_certified_connectedOpen d hGood q hq
  let S : Set ℂ := badᶜ
  let s₀ : S := ⟨0, h0⟩
  let s₁ : S := ⟨1, h1⟩
  let g (s : S) := witnessLineCubicParameter q s.val
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hConn.isConnected.2
  have h₀ : g s₀ = cubicWitnessPlaneParameter := by
    change (branchLineFromWitness q 0).toPlaneParameter = cubicWitnessPlaneParameter
    rw [branchLineFromWitness_zero, cubicWitnessBranchParameter_toPlane]
  have h₁ : g s₁ = q.toPlaneParameter := by
    change (branchLineFromWitness q 1).toPlaneParameter = q.toPlaneParameter
    rw [branchLineFromWitness_one]
  have hO : IsOpen S := hfin.isClosed.isOpen_compl
  have hRank := hLocal q S hO hIn
  have hBase : F (g s₀) 3 ⊓ cubicFamilyOddIH4 (g s₀) = ⊥ := by
    rw [h₀]
    exact hZero
  have hTate (z : cubicFamilyIntersectionCohomology (g s₁) 4)
      (hz : cubicFamilyIH4Sign (g s₁) z = -z) : z ∈ (H (g s₁)).hodgeClasses 2 :=
    cubicFamilyOdd_type22_of_locallyConstant_filtrationRank g (fun s => H (g s))
      (fun s => F (g s)) (fun s => hF (g s)) (fun s => hDeck (g s))
      (fun s => hFinite (g s)) hRank s₀ hBase s₁ z hz
  rw [h₁] at hTate
  exact hTate x hx

/-- Any weight-four middle-type result on the joint polynomial open
holds on every allowed branch slice away from finitely many original
parameters, uniformly after every positive power base change. -/
theorem exists_periodRestriction_cofinite_odd_type22_of_jointOpen
    (d : MvPolynomial CubicBranchParameterIndex ℂ) (hd : d ≠ 0)
    (H : ∀ q, Pure (cubicFamilyIntersectionCohomology q 4) 4)
    (hGood : ∀ t : CubicBranchParameter, eval t d ≠ 0 →
      Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma))
    (hType : ∀ (t : CubicBranchParameter), eval t d ≠ 0 →
      ∀ x : cubicFamilyIntersectionCohomology t.toPlaneParameter 4,
        cubicFamilyIH4Sign t.toPlaneParameter x = -x → x ∈ (H t.toPlaneParameter).hodgeClasses 2) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t →
      ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let u : CubicBranchParameter := Sum.elim t.points (fun _ => c ^ m)
        c ≠ 0 ∧ Function.Injective u.points ∧ u.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients u.rows u.gamma) = range (movingSectionAmbientPoint u.rows u.gamma) ∧
          ∀ x : cubicFamilyIntersectionCohomology u.toPlaneParameter 4,
            cubicFamilyIH4Sign u.toPlaneParameter x = -x → x ∈ (H u.toPlaneParameter).hodgeClasses 2 := by
  obtain ⟨r, hR⟩ := exists_periodBranchRestriction_of_jointPrincipalOpen d hd
  refine ⟨r,fun t ht m hm => ?_⟩
  obtain ⟨bad,hFin,hOutside⟩ := (hR t ht).2 m hm
  refine ⟨bad,hFin,fun c hc => ?_⟩
  obtain ⟨hn,hD⟩ := hOutside c hc
  obtain ⟨hI,hC,hJ⟩ := hGood _ hD
  exact ⟨hn,hI,hC,hJ,hType _ hD⟩

#print axioms branchAbsolute_odd_type22_of_witnessLineRanks
#print axioms exists_periodRestriction_cofinite_odd_type22_of_jointOpen

end
end MumfordUpstream.CubicAmbientTopology

