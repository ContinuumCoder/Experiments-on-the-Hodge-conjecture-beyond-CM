import MumfordUpstream.PureHodgeImage
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
import OAI.AlgebraicGeometry.Betti.ProjectiveCohomology
import OAI.AlgebraicGeometry.ComplexMultiplication.ProjectiveRationalFilteredClasses
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition
import OAI.AlgebraicTopology.DeRham.Comparison.RationalHodgeClasses

/-! The native Hodge decomposition on smooth projective Betti
cohomology as a pure rational Hodge structure. -/

namespace MumfordUpstream.ProjectiveBettiPure

open CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ProjectiveRationalFilteredClasses
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Constructions
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400

private theorem coefficientEquiv_conjugate (X : IntegralProjectiveVariety) (n : ℕ) (hn : 0 < n)
    (a : ℂ ⊗[ℚ] X.rationalCohomology n) :
    bettiComplexificationEquiv X n (conjugate (X.rationalCohomology n) a) =
      bettiConjugation X.presentation n (bettiComplexificationEquiv X n a) := by
  cases n with
  | zero => omega
  | succ n =>
    induction a using TensorProduct.inductionOn with
    | tmul z x =>
      change singularCohomologyComplexification _ (n+1) (conjugate _ (z ⊗ₜ[ℚ] x)) =
        bettiConjugation X.presentation (n+1) (singularCohomologyComplexification _ _ (z ⊗ₜ[ℚ] x))
      rw [conjugate_tmul, singularCohomologyComplexification_tmul,
        singularCohomologyComplexification_tmul, map_smulₛₗ]
      exact congrArg (fun v : X.presentation.complexCohomology (n+1) => Complex.conjAe z • v)
        (projectiveBettiConjugation_rational_positive X.presentation n x).symm
    | add a b ha hb => simp only [map_add, ha, hb]

private def unindexedPiece (X : IntegralProjectiveVariety) (n : ℕ) (i : Bidegree n) :
    Submodule ℂ (ℂ ⊗[ℚ] X.rationalCohomology n) :=
  (Submodule.orderIsoMapComap (bettiComplexificationEquiv X n)).symm (hodgePiece X.presentation n i)

private def bettiPiece (X : IntegralProjectiveVariety) (n p q : ℕ) :
    Submodule ℂ (ℂ ⊗[ℚ] X.rationalCohomology n) :=
  if h : p + q = n then unindexedPiece X n ⟨(p,q),h⟩ else ⊥

private theorem bettiPieces_internal (X : IntegralProjectiveVariety) (n : ℕ) :
    DirectSum.IsInternal (fun i : ℕ × ℕ => bettiPiece X n i.1 i.2) := by
  let e := (Submodule.orderIsoMapComap (bettiComplexificationEquiv X n)).symm
  let H := hodgePiece X.presentation n
  have hH := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top H).mp
    (hodge_decomposition_and_filtration X.presentation n).1
  have hIndependent : iSupIndep (unindexedPiece X n) := (iSupIndep_map_orderIso_iff e).mpr hH.1
  have hTop : (⨆ i, unindexedPiece X n i) = ⊤ := by
    change (⨆ i, e (H i)) = ⊤
    rw [← e.map_iSup, hH.2, e.map_top]
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    change Disjoint (bettiPiece X n i.1 i.2) (⨆ j : ℕ × ℕ, ⨆ (_ : j ≠ i), bettiPiece X n j.1 j.2)
    by_cases hi : i.1 + i.2 = n
    · rw [bettiPiece, dite_eq_left hi]
      apply (hIndependent ⟨i,hi⟩).mono le_rfl
      refine iSup_le fun j => iSup_le fun hj => ?_
      by_cases hj' : j.1 + j.2 = n
      · rw [bettiPiece, dite_eq_left hj']
        exact le_iSup_of_le ⟨j,hj'⟩ (le_iSup_of_le (fun eq => hj (congrArg Subtype.val eq)) le_rfl)
      · rw [bettiPiece, dite_eq_right hj']
        exact bot_le
    · rw [bettiPiece, dite_eq_right hi]
      exact disjoint_bot_left
  · apply top_unique
    rw [← hTop]
    refine iSup_le fun i => le_iSup_of_le i.val ?_
    rw [bettiPiece, dite_eq_left i.property]

/-- The Hodge pieces of the pure rational structure are the actual
native projective Betti pieces under the complexification equivalence. -/
def projectiveBettiPure (X : IntegralProjectiveVariety) (n : ℕ) (hn : 0 < n) :
    Pure (X.rationalCohomology n) n where
  piece := bettiPiece X n
  piece_eq_bot_of_add_ne p q hpq := dite_eq_right hpq
  isInternal := bettiPieces_internal X n
  conjugate_mem_iff p q x := by
    by_cases h : p + q = n
    · have h' : q + p = n := Nat.add_comm q p ▸ h
      rw [bettiPiece, dite_eq_left h, bettiPiece, dite_eq_left h']
      change bettiComplexificationEquiv X n (conjugate _ x) ∈ hodgePiece X.presentation n ⟨(p,q),h⟩ ↔
        bettiComplexificationEquiv X n x ∈ hodgePiece X.presentation n ⟨(q,p),h'⟩
      rw [coefficientEquiv_conjugate X n hn]
      exact (bettiConjugation_mem_iff X.presentation n ⟨(q,p),h'⟩ _).symm
    · have h' : q + p ≠ n := Nat.add_comm q p ▸ h
      rw [bettiPiece, dite_eq_right h, bettiPiece, dite_eq_right h']
      simp only [Submodule.mem_bot]
      constructor
      · intro h0
        simpa only [conjugate_conjugate, map_zero] using congrArg (conjugate (X.rationalCohomology n)) h0
      · rintro rfl
        exact map_zero _

theorem projectiveBettiPure_piece {X : IntegralProjectiveVariety} {n p q : ℕ}
    (hn : 0 < n) (hpq : p+q = n) (x : ℂ ⊗[ℚ] X.rationalCohomology n) :
    x ∈ (projectiveBettiPure X n hn).piece p q ↔
      bettiComplexificationEquiv X n x ∈ hodgePiece X.presentation n ⟨(p,q),hpq⟩ := by
  change x ∈ bettiPiece X n p q ↔ _
  rw [bettiPiece, dite_eq_left hpq]
  rfl

theorem projectiveBettiPure_hodgeClasses_two (X : IntegralProjectiveVariety) :
    (projectiveBettiPure X 4 (by decide)).hodgeClasses 2 = X.rationalHodgeClasses 2 := by
  ext x
  change ofBase ℚ (X.rationalCohomology 4) x ∈ (projectiveBettiPure X 4 (by decide)).piece 2 2 ↔
    X.rationalCohomologyInclusion 4 x ∈ X.pureBettiSubspace 2 2
  rw [projectiveBettiPure_piece (X := X) (n := 4) (p := 2) (q := 2) (by decide) (by decide)]
  have hc : bettiComplexificationEquiv X 4 (ofBase ℚ (X.rationalCohomology 4) x) =
      (X.rationalCohomologyInclusion 4 x : X.complexCohomology 4) := by
    change singularCohomologyComplexification _ 4 ((1 : ℂ) ⊗ₜ[ℚ] x) = _
    rw [singularCohomologyComplexification_tmul, one_smul]
    rfl
  change _ ↔ (X.rationalCohomologyInclusion 4 x : X.complexCohomology 4) ∈ _
  rw [hc]
  exact hodgePiece_mem_iff_native X 4 ⟨(2,2),rfl⟩ _

private abbrev rationalPullback {X Y : IntegralProjectiveVariety} (f : X.toOver ⟶ Y.toOver) (n : ℕ) :=
  (schemeBettiMap (ModuleCat.of ℚ ℚ) n f).hom

private theorem coefficientEquiv_pullback {X Y : IntegralProjectiveVariety} (f : X.toOver ⟶ Y.toOver)
    (n : ℕ) (x : ℂ ⊗[ℚ] Y.rationalCohomology n) :
    bettiComplexificationEquiv X n ((rationalPullback f n).baseChange ℂ x) =
      X.complexBettiPullback f n (bettiComplexificationEquiv Y n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    change singularCohomologyComplexification _ n ((rationalPullback f n).baseChange ℂ (z ⊗ₜ[ℚ] x)) =
      X.complexBettiPullback f n (singularCohomologyComplexification _ n (z ⊗ₜ[ℚ] x))
    rw [LinearMap.baseChange_tmul, singularCohomologyComplexification_tmul,
      singularCohomologyComplexification_tmul, map_smul]
    exact congrArg (fun v : X.complexCohomology n => z • v)
      (ConcreteCategory.congr_hom (X.rationalCohomologyInclusion_pullback f n) x)
  | add a b ha hb => simp only [map_add, ha, hb]

theorem projectiveBettiPure_pullback_piece {X Y : IntegralProjectiveVariety} (f : X.toOver ⟶ Y.toOver)
    (n : ℕ) (hn : 0 < n) (p q : ℕ) (x : ℂ ⊗[ℚ] Y.rationalCohomology n)
    (hx : x ∈ (projectiveBettiPure Y n hn).piece p q) :
    (rationalPullback f n).baseChange ℂ x ∈ (projectiveBettiPure X n hn).piece p q := by
  by_cases hpq : p+q = n
  · subst n
    rw [projectiveBettiPure_piece hn rfl] at hx ⊢
    rw [coefficientEquiv_pullback]
    apply (hodgePiece_mem_iff_native X (p+q) ⟨(p,q),rfl⟩ _).mpr
    apply X.complexBettiPullback_mem_pureBettiSubspace f p q
    exact (hodgePiece_mem_iff_native Y (p+q) ⟨(p,q),rfl⟩ _).mp hx
  · rw [(projectiveBettiPure Y n hn).piece_eq_bot_of_add_ne p q hpq, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _

#print axioms projectiveBettiPure
#print axioms projectiveBettiPure_hodgeClasses_two
#print axioms projectiveBettiPure_pullback_piece

end
end MumfordUpstream.ProjectiveBettiPure
