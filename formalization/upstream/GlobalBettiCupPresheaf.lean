import MumfordUpstream.CurveFiberStalk
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! Cup with a global Betti class on the presheaf of inverse-image
cohomology, with its actual value on a fibre. -/

namespace Mumford.FiberBettiStalk

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open Mumford.CurveFiberStalk (fiberInclusion)
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev P := @fiberBettiPresheaf

variable {X S : TopCat.{0}} (f : X ⟶ S) {p q : ℕ} (c : B X q)

private abbrev W (U : Opens S) := (Opens.map f).obj U

def cupGlobalBetti : P f p ⟶ P f (p + q) where
  app U := ModuleCat.ofHom ((singularCohomologyCup (R := ℚ) (TopCat.of (W f U.unop)) p q).flip
    (PB (W f U.unop).inclusion' q c))
  naturality V U u := by
    let j := (Opens.toTopCat X).map ((Opens.map f).map u.unop)
    have hj : j ≫ (W f V.unop).inclusion' = (W f U.unop).inclusion' := rfl
    have hc :
        PB j q (PB (W f V.unop).inclusion' q c) = PB (W f U.unop).inclusion' q c := by
      have h := congrArg (fun k => PB k q) hj
      simp only [PB, Functor.singularCohomologyPullback_comp] at h
      exact ConcreteCategory.congr_hom h c
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change singularCohomologyCup (R := ℚ) _ p q (PB j p z) (PB (W f U.unop).inclusion' q c) =
      PB j (p + q) (singularCohomologyCup (R := ℚ) _ p q z (PB (W f V.unop).inclusion' q c))
    rw [← hc]
    exact (singularCohomologyCup_pullback j p q z (PB (W f V.unop).inclusion' q c)).symm

theorem cupGlobalBetti_stalk (s : S) (x : (P f p).stalk s) :
    stalkToFiberBetti f s (p + q) ((stalkFunctor Coeff s).map (cupGlobalBetti f c) x) =
      singularCohomologyCup (R := ℚ) (fiberSpace f s) p q (stalkToFiberBetti f s p x)
        (PB (fiberInclusion f s) q c) := by
  obtain ⟨U,hU,z,rfl⟩ := (P f p).exists_germ_eq x
  rw [stalkFunctor_map_germ_apply]
  let j := fiberToOpen f s U hU
  have hj : j ≫ (W f U).inclusion' = fiberInclusion f s := rfl
  have hc :
      PB j q (PB (W f U).inclusion' q c) = PB (fiberInclusion f s) q c := by
    have h := congrArg (fun k => PB k q) hj
    simp only [PB, Functor.singularCohomologyPullback_comp] at h
    exact ConcreteCategory.congr_hom h c
  have h₁ (v : (P f (p + q)).obj (op U)) :
      stalkToFiberBetti f s (p + q) ((P f (p + q)).germ U s hU v) = PB j (p + q) v :=
    ConcreteCategory.congr_hom (germ_stalkToFiberBetti f s (p + q) U hU) v
  have h₂ : stalkToFiberBetti f s p ((P f p).germ U s hU z) = PB j p z :=
    ConcreteCategory.congr_hom (germ_stalkToFiberBetti f s p U hU) z
  rw [h₁,h₂,← hc]
  exact singularCohomologyCup_pullback j p q z (PB (W f U).inclusion' q c)

#print axioms cupGlobalBetti
#print axioms cupGlobalBetti_stalk

end

end Mumford.FiberBettiStalk
