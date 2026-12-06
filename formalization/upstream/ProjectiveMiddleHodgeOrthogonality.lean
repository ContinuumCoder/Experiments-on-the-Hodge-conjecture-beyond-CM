import MumfordUpstream.CurveCupHodge
import MumfordUpstream.ProjectiveBettiPure

/-! The Hodge projectors are adjoint to the complementary projectors
for the unmodified middle Poincaré form. -/

namespace Mumford.Betti

open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CupPurity.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev H (W : Variety) := projectiveBettiPure W 4 (by decide)
private abbrev B (W : Variety) (hW : W.complexDimension = 4) :=
  LinearMap.BilinForm.baseChange ℂ (pairingLinear W 4 4 (by rw [hW]))

theorem projectiveComplementaryCup_eq_zero (W : Variety) (n m : ℕ)
    (hW : n + m = 2 * W.complexDimension) (i : Bidegree n) (j : Bidegree m)
    (hij : i.val.1 + j.val.1 ≠ i.val.2 + j.val.2)
    (a : W.complexCohomology n) (b : W.complexCohomology m)
    (ha : a ∈ hodgePiece W.presentation n i) (hb : b ∈ hodgePiece W.presentation m j) :
    singularCohomologyCup (R := ℂ) (OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace W.toOver)
      n m a b = 0 := by
  have ha' := (hodgePiece_mem_iff_native W n i a).mp ha
  have hb' := (hodgePiece_mem_iff_native W m j b).mp hb
  obtain ⟨⟨p,q⟩,hpq⟩ := i
  obtain ⟨⟨r,s⟩,hrs⟩ := j
  change p + q = n at hpq
  change r + s = m at hrs
  subst n
  subst m
  exact pure_top_cup_eq_zero W p q r s hW hij a b ha' hb'

theorem projectiveMiddlePairing_hodgePiece_eq_zero (W : Variety)
    (hW : W.complexDimension = 4) (i j : ℕ × ℕ) (hij : j ≠ i.swap)
    {x y : ℂ ⊗[ℚ] W.rationalCohomology 4} (hx : x ∈ (H W).piece i.1 i.2)
    (hy : y ∈ (H W).piece j.1 j.2) : B W hW x y = 0 := by
  by_cases hi : i.1 + i.2 = 4
  · by_cases hj : j.1 + j.2 = 4
    · have hne : i.1 + j.1 ≠ i.2 + j.2 := by
        intro hh
        exact hij (Prod.ext (by dsimp; omega) (by dsimp; omega))
      have hx' := (projectiveBettiPure_piece (X := W) (by decide) hi x).mp hx
      have hy' := (projectiveBettiPure_piece (X := W) (by decide) hj y).mp hy
      apply pairingLinear_baseChange_eq_zero_of_middleCup_eq_zero W 4 (by rw [hW])
      exact projectiveComplementaryCup_eq_zero W 4 4 (by rw [hW]) ⟨i,hi⟩ ⟨j,hj⟩ hne _ _ hx' hy'
    · rw [(H W).piece_eq_bot_of_add_ne j.1 j.2 hj, Submodule.mem_bot] at hy
      rw [hy,map_zero]
  · rw [(H W).piece_eq_bot_of_add_ne i.1 i.2 hi, Submodule.mem_bot] at hx
    rw [hx,map_zero,LinearMap.zero_apply]

theorem projectiveMiddlePairing_projector_adjoint (W : Variety) (hW : W.complexDimension = 4)
    (i : ℕ × ℕ) (x y : ℂ ⊗[ℚ] W.rationalCohomology 4) :
    B W hW (pureProjector (H W) i x) y = B W hW x (pureProjector (H W) i.swap y) := by
  let P (j : ℕ × ℕ) := (H W).piece j.1 j.2
  have hTop : (⨆ j, P j) = ⊤ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top P).mp (H W).isInternal |>.2
  have hx : x ∈ ⨆ j, P j := hTop.symm ▸ Submodule.mem_top
  have hy : y ∈ ⨆ j, P j := hTop.symm ▸ Submodule.mem_top
  apply Submodule.iSup_induction P (motive := fun a =>
    B W hW (pureProjector (H W) i a) y = B W hW a (pureProjector (H W) i.swap y)) hx
  · intro j a ha
    apply Submodule.iSup_induction P (motive := fun b =>
      B W hW (pureProjector (H W) i a) b = B W hW a (pureProjector (H W) i.swap b)) hy
    · intro k b hb
      by_cases hj : j = i <;> by_cases hk : k = i.swap
      · subst j
        subst k
        rw [pureProjector_apply_of_mem (H W) i ha,pureProjector_apply_of_mem (H W) i.swap hb]
      · subst j
        rw [pureProjector_apply_of_mem (H W) i ha,pureProjector_apply_of_mem_ne (H W) hb hk,map_zero]
        exact projectiveMiddlePairing_hodgePiece_eq_zero W hW i k hk ha hb
      · subst k
        rw [pureProjector_apply_of_mem_ne (H W) ha hj,pureProjector_apply_of_mem (H W) i.swap hb,
          map_zero,LinearMap.zero_apply]
        have hk : i.swap ≠ j.swap := fun hh => hj (by simpa only [Prod.swap_swap] using congrArg Prod.swap hh.symm)
        exact (projectiveMiddlePairing_hodgePiece_eq_zero W hW j i.swap hk ha hb).symm
      · rw [pureProjector_apply_of_mem_ne (H W) ha hj,pureProjector_apply_of_mem_ne (H W) hb hk,
          map_zero,LinearMap.zero_apply,map_zero]
    · simp only [map_zero]
    · intro a b ha hb
      simp only [map_add,ha,hb]
  · simp only [map_zero,LinearMap.zero_apply]
  · intro a b ha hb
    simp only [map_add,LinearMap.add_apply,ha,hb]

#print axioms projectiveMiddlePairing_hodgePiece_eq_zero
#print axioms projectiveMiddlePairing_projector_adjoint

end
end Mumford.Betti
