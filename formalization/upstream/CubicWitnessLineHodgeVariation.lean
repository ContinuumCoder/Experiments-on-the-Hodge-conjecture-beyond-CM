import MumfordUpstream.HodgeFiltrationVariation
import MumfordUpstream.CubicWitnessLineClosedFamily
import MumfordUpstream.StratifiedProductFiber

/-! The pure variation on a certified line propagates the fixed odd
Hodge vanishing to the actual ordered-branch fibres. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.HodgeFiltrationVariation
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev V (q : CubicBranchParameter) {S : Set ℂ} (s : S) : Type :=
  ↥(cubicFamilyIntersectionCohomology (witnessLineCubicParameter q s.val) 4)

/-- Pure intersection Hodge realizations on the certified lines,
with variations on those same rational intersection groups. -/
def CertifiedLineIHVariation (H : ∀ q, Pure (cubicFamilyIntersectionCohomology q 4) 4) : Prop :=
  ∀ (q : CubicBranchParameter) (S : Set ℂ), IsOpen S →
    (∀ s ∈ S, let t := branchLineFromWitness q s
      Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma)) →
    Nonempty (PureIHVariationWithSign (V q (S := S)) 4
      (fun s : S => H (witnessLineCubicParameter q s.val))
      (fun s : S => cubicFamilyIH4Sign (witnessLineCubicParameter q s.val)))

/-- A polarizable pure variation and its negative Hodge subbundle give
middle Hodge type on each connected certified line through the witness. -/
theorem branchAbsolute_odd_type22_of_witnessLineVariations
    (d : MvPolynomial CubicBranchParameterIndex ℂ)
    (hGood : ∀ t : CubicBranchParameter, eval t d ≠ 0 → Function.Injective t.points ∧
      t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma))
    (H : ∀ q, Pure (cubicFamilyIntersectionCohomology q 4) 4)
    (hVariation : CertifiedLineIHVariation H)
    (hZero : pureFiltration (H cubicWitnessPlaneParameter) 3 ⊓ cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥)
    (q : CubicBranchParameter) (hq : eval q d ≠ 0)
    (x : cubicFamilyIntersectionCohomology q.toPlaneParameter 4)
    (hx : cubicFamilyIH4Sign q.toPlaneParameter x = -x) :
    x ∈ (H q.toPlaneParameter).hodgeClasses 2 := by
  obtain ⟨bad,hFin,h0,h1,hConn,hIn⟩ := branchLine_has_certified_connectedOpen d hGood q hq
  let S : Set ℂ := badᶜ
  let s₀ : S := ⟨0,h0⟩
  let s₁ : S := ⟨1,h1⟩
  let g (s : S) := witnessLineCubicParameter q s.val
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hConn.isConnected.2
  obtain ⟨W⟩ := hVariation q S hFin.isClosed.isOpen_compl hIn
  have h0 : g s₀ = cubicWitnessPlaneParameter := by
    change (branchLineFromWitness q 0).toPlaneParameter = cubicWitnessPlaneParameter
    rw [branchLineFromWitness_zero,cubicWitnessBranchParameter_toPlane]
  have h1 : g s₁ = q.toPlaneParameter := by
    change (branchLineFromWitness q 1).toPlaneParameter = q.toPlaneParameter
    rw [branchLineFromWitness_one]
  let F (s : S) := pureFiltration (H (g s))
  let E (s : S) := ↥(F s 3 ⊓ cubicFamilyOddIH4 (g s))
  have hFinite (s : S) : FiniteDimensional ℂ (E s) := (W.negativeFiltration 3).finiteDimensional s
  have hRank : IsLocallyConstant (fun s => Module.finrank ℂ (E s)) :=
    locallyConstant_finrank_of_local_fibre_equiv E (W.negativeFiltration 3).eventually_linearEquiv
  have hBase : F s₀ 3 ⊓ cubicFamilyOddIH4 (g s₀) = ⊥ := by
    change pureFiltration (H (g s₀)) 3 ⊓ cubicFamilyOddIH4 (g s₀) = ⊥
    rwa [h0]
  have hType (z : cubicFamilyIntersectionCohomology (g s₁) 4)
      (hz : cubicFamilyIH4Sign (g s₁) z = -z) : z ∈ (H (g s₁)).hodgeClasses 2 :=
    cubicFamilyOdd_type22_of_locallyConstant_filtrationRank g (fun s => H (g s)) F
      (fun s p r hp => piece_le_pureFiltration _ p r (by exact_mod_cast hp))
      (fun s p r => W.signPreservesHodge s p r) hFinite hRank s₀ hBase s₁ z hz
  rw [h1] at hType
  exact hType x hx

/-- The joint principal-open result yields a cofinite fibre statement
for each allowed power of the original Gaussian parameter. -/
theorem exists_periodRestriction_cofinite_odd_type22_of_IHVariations
    (d : MvPolynomial CubicBranchParameterIndex ℂ) (hd : d ≠ 0)
    (hGood : ∀ t : CubicBranchParameter, eval t d ≠ 0 → Function.Injective t.points ∧
      t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma))
    (H : ∀ q, Pure (cubicFamilyIntersectionCohomology q 4) 4)
    (hVariation : CertifiedLineIHVariation H)
    (hZero : pureFiltration (H cubicWitnessPlaneParameter) 3 ⊓ cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t →
      ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let u : CubicBranchParameter := Sum.elim t.points (fun _ => c ^ m)
        c ≠ 0 ∧ Function.Injective u.points ∧ u.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients u.rows u.gamma) = range (movingSectionAmbientPoint u.rows u.gamma) ∧
          ∀ x : cubicFamilyIntersectionCohomology u.toPlaneParameter 4,
            cubicFamilyIH4Sign u.toPlaneParameter x = -x → x ∈ (H u.toPlaneParameter).hodgeClasses 2 :=
  exists_periodRestriction_cofinite_odd_type22_of_jointOpen d hd H hGood
    (branchAbsolute_odd_type22_of_witnessLineVariations d hGood H hVariation hZero)

#print axioms branchAbsolute_odd_type22_of_witnessLineVariations
#print axioms exists_periodRestriction_cofinite_odd_type22_of_IHVariations

end
end MumfordUpstream.CubicAmbientTopology
