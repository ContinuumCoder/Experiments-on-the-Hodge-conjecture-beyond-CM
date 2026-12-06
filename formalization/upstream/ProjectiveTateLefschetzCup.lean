import MumfordUpstream.ProjectiveDegreeSixHodgeType
import OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity

/-! Cup with a rational class of type (1,1) has the native shift of
bidegrees. It kills nonmiddle fourth-cohomology types on a projective
fourfold with Tate degree-two cohomology. -/

namespace Mumford.Betti

open CategoryTheory
open MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomologyComplexCup.Constructions
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Xₐ (W : Variety) := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace W.toOver

/-- Left cup with the specified rational degree-two class. -/
def rationalLefschetzCup (W : Variety) (c : W.rationalCohomology 2) (n : ℕ) :
    W.rationalCohomology n →ₗ[ℚ] W.rationalCohomology (2+n) :=
  singularCohomologyCup (R := ℚ) (Xₐ W) 2 n c

theorem rationalLefschetzCup_complexification (W : Variety) (c : W.rationalCohomology 2) (n : ℕ)
    (x : ℂ ⊗[ℚ] W.rationalCohomology n) :
    bettiComplexificationEquiv W (2+n) ((rationalLefschetzCup W c n).baseChange ℂ x) =
      singularCohomologyCup (R := ℂ) (Xₐ W) 2 n (W.rationalCohomologyInclusion 2 c)
        (bettiComplexificationEquiv W n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change singularCohomologyComplexification (Xₐ W) (2+n)
        ((rationalLefschetzCup W c n).baseChange ℂ (a ⊗ₜ[ℚ] x)) =
      singularCohomologyCup (R := ℂ) (Xₐ W) 2 n (W.rationalCohomologyInclusion 2 c)
        (singularCohomologyComplexification (Xₐ W) n (a ⊗ₜ[ℚ] x))
    rw [LinearMap.baseChange_tmul, singularCohomologyComplexification_tmul,
      singularCohomologyComplexification_tmul, map_smul]
    exact congrArg (a • ·) (rationalToComplex_cup (Xₐ W) 2 n c x)
  | add a b ha hb =>
    simp only [map_add,ha,hb]

private theorem projectiveCup_hodgePiece_one_one (W : Variety) (c : W.rationalCohomology 2)
    (hc : c ∈ W.rationalHodgeClasses 1) (n : ℕ) (i : Bidegree n)
    (a : W.complexCohomology n) (ha : a ∈ hodgePiece W.presentation n i) :
    singularCohomologyCup (R := ℂ) (Xₐ W) 2 n (W.rationalCohomologyInclusion 2 c) a ∈
      hodgePiece W.presentation (2+n) ⟨(1+i.val.1,1+i.val.2), by have := i.property; omega⟩ := by
  obtain ⟨⟨p,q⟩,hpq⟩ := i
  change p + q = n at hpq
  subst n
  have h := (hodgePiece_mem_iff_native W (p+q) ⟨(p,q),rfl⟩ a).mp ha
  apply (hodgePiece_mem_iff_native W (2+(p+q)) ⟨(1+p,1+q),(add_add_add_comm 1 1 p q).symm⟩ _).mpr
  exact projectiveCup_mem_pure W 1 1 p q _ a hc h

/-- Lefschetz multiplication takes the whole second cohomology to
middle type and kills the nonmiddle types in degree four. -/
theorem projectiveFourfold_tateLefschetzCups (W : Variety) (hW : W.complexDimension = 4)
    (hT : W.rationalHodgeClasses 1 = ⊤) (c : W.rationalCohomology 2) :
    (∀ x, (rationalLefschetzCup W c 2).baseChange ℂ x ∈
      (projectiveBettiPure W 4 (by decide)).piece 2 2) ∧
    (∀ (i : ℕ × ℕ), i ≠ (2,2) → ∀ x ∈ (projectiveBettiPure W 4 (by decide)).piece i.1 i.2,
      (rationalLefschetzCup W c 4).baseChange ℂ x = 0) := by
  have hc : c ∈ W.rationalHodgeClasses 1 := hT.ge Submodule.mem_top
  constructor
  · intro x
    apply (projectiveBettiPure_piece (X := W) (by decide) (show 2+2=4 from rfl) _).mpr
    rw [rationalLefschetzCup_complexification W c 2 x]
    apply projectiveCup_hodgePiece_one_one W c hc 2 ⟨(1,1),rfl⟩
    exact (projectiveDegreeTwo_hodgePiece_eq_top W hT).ge Submodule.mem_top
  · intro i hi x hx
    by_cases hd : i.1 + i.2 = 4
    · have hne : 1+i.1 ≠ 1+i.2 := by
        intro h
        apply hi
        exact Prod.ext (by omega) (by omega)
      let j : Bidegree 6 := ⟨(1+i.1,1+i.2),by dsimp; omega⟩
      have hx' := (projectiveBettiPure_piece (X := W) (by decide) hd x).mp hx
      apply (bettiComplexificationEquiv W 6).injective
      rw [map_zero,rationalLefschetzCup_complexification W c 4 x]
      have hz := projectiveCup_hodgePiece_one_one W c hc 4 ⟨i,hd⟩ _ hx'
      change _ ∈ hodgePiece W.presentation 6 j at hz
      rw [projectiveFourfold_degreeSix_offDiagonal_eq_bot W hW hT j hne,Submodule.mem_bot] at hz
      exact hz
    · rw [(projectiveBettiPure W 4 (by decide)).piece_eq_bot_of_add_ne i.1 i.2 hd,Submodule.mem_bot] at hx
      rw [hx,map_zero]

#print axioms rationalLefschetzCup_complexification
#print axioms projectiveFourfold_tateLefschetzCups

end
end Mumford.Betti
