import MumfordUpstream.InvariantOpenRelativeBettiDeck

/-! # Cohomology of the geometric supported injective pullback on an invariant open -/

namespace MumfordUpstream.InvariantOpenSupportSheafCohomology

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.InvariantOpenRelativeBettiDeck MumfordUpstream.SupportedInjectiveCohomologyDeck
open MumfordUpstream.SingularResolutionDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 840000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (X : TopCat.{0}) := X.Sheaf Ab
variable {X : TopCat.{0}} (e : X ≅ X)
private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
local instance additive : (P e).Additive where map_add := by intros; rfl
local instance equivalence : (P e).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (P e) (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))).isEquivalence_functor

private abbrev K (O : Opens X) : CochainComplex.Plus (AS X) :=
  ⟨supportedInjectiveComplex X O, ⟨0, inferInstance⟩⟩
private abbrev H (n : ℕ) := HomologicalComplex.homologyFunctor (AS X) (.up ℤ) (n : ℤ)
private abbrev u (O : Opens X) (n : ℕ) := (((K O).obj.sc (n : ℤ)).mapHomologyIso (P e)).hom

private theorem castCohomology (U V : Opens X) (q : U = V) (n : ℕ) :
    homologyMap ((((P e).mapCochainComplexPlus).map (eqToHom (congrArg K q))).hom) (n : ℤ) ≫ u e V n =
      u e U n ≫ (P e).map (eqToHom (congrArg (fun W => (K W).obj.homology (n : ℤ)) q)) := by
  subst V
  simp

/-- On the actual cohomology sheaf, the deck map with a fixed complement is
the normalized geometric deck map followed by the equality of complements. -/
theorem invariantOpenSupportedInjectiveDeck_cohomology (O : Opens X) (h : (Opens.map e.hom).obj O = O) (n : ℕ) :
    homologyMap (invariantOpenSupportedInjectiveDeck e O h).hom (n : ℤ) ≫ u e O n =
      supportedInjectiveCohomologyDeck e O n ≫
        (P e).map (eqToHom (congrArg (fun W => (K W).obj.homology (n : ℤ)) h)) := by
  let U := (Opens.map e.hom).obj O
  let a := supportedInjectiveDeckPullback e O
  let b := (P e).mapCochainComplexPlus.map (eqToHom (congrArg K h))
  let M := HomologicalComplex.homologyFunctor (AS X) (.up ℤ) (n : ℤ)
  let c := (P e).map (eqToHom (congrArg (fun W => (K W).obj.homology (n : ℤ)) h))
  have hb : M.map b.hom ≫ u e O n = u e U n ≫ c := castCohomology e U O h n
  change M.map (a.hom ≫ b.hom) ≫ u e O n = (M.map a.hom ≫ u e U n) ≫ c
  rw [M.map_comp, Category.assoc, hb, Category.assoc]

#print axioms invariantOpenSupportedInjectiveDeck_cohomology

end

end MumfordUpstream.InvariantOpenSupportSheafCohomology
