import MumfordUpstream.RationalLocalSystemMonodromy

/-! For the native rational local system, a continuous path of actual
germs gives the endpoint of parallel transport. -/

namespace MumfordUpstream.RationalLocalSystemMonodromy

open CategoryTheory Set TopologicalSpace
open TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open Mumford.RationalLocalSystemTransport Mumford.EtaleGermTransport Mumford.CoveringPathTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := unitInterval
private abbrev ST {X : TopCat.{0}} (s : X) := rationalStalkFunctor s

theorem pathTransport_eq_of_continuous_germ_lift {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    (F : RationalSheaves X) (hF : HasLocalGermBasis F) {s t : X}
    (p : Path s t) (lift : C(I,TopCat.Presheaf.EtaleSpace F.obj))
    (hBase : EtaleSpace.base ∘ lift = p)
    (a : (ST s).obj F) (b : (ST t).obj F)
    (h0 : lift 0 = ⟨s,a⟩) (h1 : lift 1 = ⟨t,b⟩) :
    (pathTransport F hF).along (Path.Homotopic.Quotient.mk p) a = b := by
  let cov := EtaleSpace.isCoveringMap_base (F := F.obj) hF.hasLocalGermCharts
  change germAlong F.obj cov (Path.Homotopic.Quotient.mk p) a = b
  apply (stalkEquivFibre F.obj t).injective
  apply Subtype.ext
  rw [germAlong, Equiv.apply_symm_apply, transport_eq_apply_one cov hBase h0]
  exact h1

#print axioms pathTransport_eq_of_continuous_germ_lift

end

end MumfordUpstream.RationalLocalSystemMonodromy
