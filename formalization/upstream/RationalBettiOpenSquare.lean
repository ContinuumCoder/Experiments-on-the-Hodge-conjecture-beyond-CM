import MumfordUpstream.FiberBettiStalk
import MumfordUpstream.RelativeSupportPullback

/-! Ordinary Betti pullback on the presheaf of fibres over all opens. -/

namespace MumfordUpstream.RationalBettiOpenSquare

open CategoryTheory TopologicalSpace Opposite
open Mumford.FiberBettiStalk
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private abbrev Q := ModuleCat.of ℚ ℚ

variable {X U S : TopCat.{0}} (i : U ⟶ X) (f : X ⟶ S)

/-- Over an open of the base, restrict ordinary Betti cohomology by
pullback along the actual map of inverse images. -/
def bettiSourceRestriction (n : ℕ) : fiberBettiPresheaf f n ⟶ fiberBettiPresheaf (i ≫ f) n where
  app V := Functor.singularCohomologyPullback Q (inverseImageOpenMap i ((Opens.map f).obj V.unop)) n
  naturality V W m := by
    let a := inverseImageOpenMap i ((Opens.map f).obj V.unop)
    let b := inverseImageOpenMap i ((Opens.map f).obj W.unop)
    let c := (Opens.toTopCat X).map ((Opens.map f).map m.unop)
    let d := (Opens.toTopCat U).map ((Opens.map (i ≫ f)).map m.unop)
    change Functor.singularCohomologyPullback Q c n ≫ Functor.singularCohomologyPullback Q b n =
      Functor.singularCohomologyPullback Q a n ≫ Functor.singularCohomologyPullback Q d n
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp]
    congr 1

#print axioms bettiSourceRestriction

end
end MumfordUpstream.RationalBettiOpenSquare
