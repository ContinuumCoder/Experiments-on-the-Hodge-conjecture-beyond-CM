import MumfordUpstream.FlatHilbertSurfaceTransport
import MumfordUpstream.FiniteCoverGermEvaluation

/-! The classical monodromy theorem for local systems, expressed using
actual sheaf germs and homotopy classes of paths. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream

noncomputable section

/-- On a connected, locally contractible space the stalk functor on rational
local systems is fully faithful as a functor to monodromy representations.
Transport is given by continuation of local sections, and a finite covering
gives the permutation representation on its fibre. -/
structure LocalSystemMonodromy (S : TopCat.{0}) where
  transport (F : RationalSheaves S) : HasLocalGermBasis F → LocalSystemPathTransport F
  continuation (F : RationalSheaves S) (hF : HasLocalGermBasis F) :
    IsLocalSectionTransport (transport F hF)
  frame (s : S) : StalkMonodromyFullFaithful S s
  loop (s : S) (F : RationalSheaves S) (hF : HasLocalGermBasis F)
      (p : FundamentalGroup S s) :
    (frame s).representation F hF p = (transport F hF).along p.toPath
  finiteCover (s : S) : FiniteCoverMonodromy s (frame s)

def ClassicalLocalSystemMonodromy : Prop :=
  ∀ (S : TopCat.{0}) [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [StronglyLocallyContractibleSpace S], Nonempty (LocalSystemMonodromy S)

theorem classicalLocalSystemMonodromy : ClassicalLocalSystemMonodromy := by
  intro S _ _ _
  refine ⟨{
    transport := RationalLocalSystemMonodromy.pathTransport
    continuation := RationalLocalSystemMonodromy.pathTransport_continuation
    frame := RationalLocalSystemMonodromy.stalkMonodromy
    loop := RationalLocalSystemMonodromy.stalkMonodromy_loop
    finiteCover := fun s {_} f hf hfin h =>
      FiniteCoverGermEvaluation.finiteCoverMonodromy s f hf hfin h }⟩

#print axioms classicalLocalSystemMonodromy

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
