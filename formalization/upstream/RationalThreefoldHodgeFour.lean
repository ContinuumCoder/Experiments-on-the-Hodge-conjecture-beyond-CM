import MumfordUpstream.SmoothProperRationalForms
import MumfordUpstream.ProjectiveHodgeExtremalVanishing
import MumfordUpstream.ComplementaryComplexCup
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition

/-! For a smooth projective rational threefold, degree-four Betti
cohomology has Hodge type (2,2). -/

namespace MumfordUpstream.RationalThreefoldHodgeFour

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CupPurity.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.HodgeTheory.Decomposition.Definitions
open Mumford.Betti.ComplementaryComplexCup
open MumfordUpstream.AffineNativeForms MumfordUpstream.ProjectiveRatioField
open MumfordUpstream.SmoothProperRationalForms MumfordUpstream.ProjectiveHodgeExtremalVanishing
open MumfordUpstream.NativeGlobalFormPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable (X : IntegralProjectiveVariety)

private theorem complementary_hodgeCup_eq_zero (p q : ℕ)
    (hd : p + q = 2 * X.complexDimension) (i : Bidegree p) (j : Bidegree q)
    (hij : i.val.1 + j.val.1 ≠ i.val.2 + j.val.2)
    (a : X.complexCohomology p) (b : X.complexCohomology q)
    (ha : a ∈ hodgePiece X.presentation p i) (hb : b ∈ hodgePiece X.presentation q j) :
    singularCohomologyCup (R := ℂ)
      (OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace X.toOver) p q a b = 0 := by
  have ha' := (hodgePiece_mem_iff_native X p i a).mp ha
  have hb' := (hodgePiece_mem_iff_native X q j b).mp hb
  obtain ⟨⟨p₁,p₂⟩,hp⟩ := i
  obtain ⟨⟨q₁,q₂⟩,hq⟩ := j
  change p₁ + p₂ = p at hp
  change q₁ + q₂ = q at hq
  subst p
  subst q
  exact pure_top_cup_eq_zero X p₁ p₂ q₁ q₂ hd hij a b ha' hb'

theorem degreeFour_hodgePiece_eq_bot_off_diagonal
    (hdim : X.complexDimension = 3)
    (h2 : hodgePiece X.presentation 2 ⟨(1,1),rfl⟩ = ⊤)
    (i : Bidegree 4) (hi : i.val.1 ≠ i.val.2) :
    hodgePiece X.presentation 4 i = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  apply (Submodule.mem_bot ℂ).mpr
  have hd : 4 + 2 = 2 * X.complexDimension := by omega
  apply eq_zero_of_forall_complementaryComplexCup_eq_zero X 4 2 hd a
  intro b
  let j : Bidegree 2 := ⟨(1,1),rfl⟩
  have hb : b ∈ hodgePiece X.presentation 2 j := by rw [h2]; trivial
  exact complementary_hodgeCup_eq_zero X 4 2 hd i j (by simpa [j] using hi) a b ha hb

/-- The degree-four third filtration vanishes for the actual rational
threefold, using the specified generic chart. -/
theorem rationalThreefold_fourthHodgeFiltration_three_eq_bot
    (hdim : X.complexDimension = 3)
    (g : affineOver (RatField (Fin 3)) ⟶ X.toOver)
    (hg : g.left (IsLocalRing.closedPoint (RatField (Fin 3))) = genericPoint X.toOver.left)
    [IsIso (Scheme.stalkClosedPointTo g.left)] :
    Target.projectiveBettiHodgeFiltration X.presentation 4 3 = ⊥ := by
  let : IsIntegral X.toOver.left := X.property
  let : Smooth X.toOver.hom := X.presentation.smooth
  let : IsProper X.toOver.hom := X.presentation.projective.isProper
  have hForms (ω : FormSection X.toOver 2) : ω = 0 :=
    positive_globalForm_eq_zero_of_rational_generic (Fin 3) g hg 2 (by decide) ω
  have h2 := projective_degreeTwo_hodgePiece_diagonal_eq_top X.presentation hForms
  rw [Projective.Filtration.projectiveBettiHodgeFiltration_eq_hodgeSum]
  apply le_antisymm _ bot_le
  refine iSup_le fun i => iSup_le fun hi => ?_
  have hne : i.val.1 ≠ i.val.2 := by
    have hs := i.property
    omega
  exact (degreeFour_hodgePiece_eq_bot_off_diagonal X hdim h2 i hne).le

#print axioms rationalThreefold_fourthHodgeFiltration_three_eq_bot

end
end MumfordUpstream.RationalThreefoldHodgeFour
