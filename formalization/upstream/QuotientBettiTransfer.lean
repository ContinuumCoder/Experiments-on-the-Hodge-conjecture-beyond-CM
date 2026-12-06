import MumfordUpstream.QuotientTrace
import MumfordUpstream.SimplicialQuotientTransfer

/-! # Betti descent and the quotient graph

A compatible simplicial orbit model supplies rational Betti descent,
including at points with stabilizers. The comparison is then used in
the trace identity for an actual common resolution.
-/

namespace Mumford.Betti

noncomputable section

open CategoryTheory AlgebraicGeometry OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicTopology.Cohomology.Singular
open Mumford.SimplicialQuotientTransfer
open Mumford.SimplicialQuotientTransfer.OrbitQuotient

private abbrev Base := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev SimplicialBetti (X : SSet.{0}) (n : ℕ) := (Basic.simplicialCochains X (ModuleCat.of ℚ ℚ)).homology n

/-- The simplicial comparison intertwines the actual pullbacks of both the
quotient projection and the action. -/
theorem betti_descends_of_simplicial_model {P Q : Base} {G : Type*} [Group G] [Fintype G]
    {S T : SSet.{0}} (D : OrbitQuotient G S T) (m : ℕ)
    (f : P ⟶ Q) (a : G → (P ⟶ P))
    (eP : schemeBetti (ModuleCat.of ℚ ℚ) P m ≃ₗ[ℚ] SimplicialBetti S m)
    (eQ : schemeBetti (ModuleCat.of ℚ ℚ) Q m ≃ₗ[ℚ] SimplicialBetti T m)
    (hprojection : ∀ b, eP (schemeBettiMap (ModuleCat.of ℚ ℚ) m f b) = cohomologyPull D.projection m (eQ b))
    (haction : ∀ g b, eP (schemeBettiMap (ModuleCat.of ℚ ℚ) m (a g) b) = cohomologyPull (D.action g) m (eP b))
    (α : schemeBetti (ModuleCat.of ℚ ℚ) P m) (hα : ∀ g, schemeBettiMap (ModuleCat.of ℚ ℚ) m (a g) α = α) :
    ∃ β : schemeBetti (ModuleCat.of ℚ ℚ) Q m, schemeBettiMap (ModuleCat.of ℚ ℚ) m f β = α := by
  let c : fixedCohomology D m := ⟨eP α, fun g => (haction g α).symm.trans (congrArg eP (hα g))⟩
  let β := eQ.symm ((cohomologyEquivFixed D m).symm c)
  refine ⟨β, eP.injective ?_⟩
  rw [hprojection, show eQ β = (cohomologyEquivFixed D m).symm c from eQ.apply_symm_apply _]
  exact congrArg Subtype.val ((cohomologyEquivFixed D m).apply_symm_apply c)

/-- The graph trace on any invariant class, once the actual projective
quotient has a compatible simplicial model. -/
theorem invariant_graph_trace_of_simplicial_model {P W R : Variety} {Q : Base}
    {G : Type*} [Group G] [Fintype G] {S T : SSet.{0}} (D : OrbitQuotient G S T)
    (p : R.toOver ⟶ P.toOver) (q : R.toOver ⟶ W.toOver)
    (f : P.toOver ⟶ Q) (r : W.toOver ⟶ Q) (hsquare : p ≫ f = q ≫ r)
    (a : G → (P.toOver ⟶ P.toOver))
    (hpp : IsProper p.left) (hq : IsProper q.left)
    (hres : UnitCap.Resolves p (Support.Construction.fullCycleSupport P))
    (hη : q.left (genericPoint R.carrier) = genericPoint W.carrier)
    (m n : ℕ) (hpDim : m + n = 2 * P.complexDimension)
    (hwDim : m + n = 2 * W.complexDimension) (hrDim : m + n = 2 * R.complexDimension)
    (eP : P.rationalCohomology m ≃ₗ[ℚ] SimplicialBetti S m)
    (eQ : schemeBetti (ModuleCat.of ℚ ℚ) Q m ≃ₗ[ℚ] SimplicialBetti T m)
    (hprojection : ∀ b, eP (schemeBettiMap (ModuleCat.of ℚ ℚ) m f b) = cohomologyPull D.projection m (eQ b))
    (haction : ∀ g b, eP (pullback (a g) m b) = cohomologyPull (D.action g) m (eP b))
    (α : P.rationalCohomology m) (hα : ∀ g, pullback (a g) m α = α) :
    let pushGraph := (pushforward q m m n hrDim hwDim).comp (pullback p m)
    let pullGraph := (pushforward p m m n hrDim hpDim).comp (pullback q m)
    pullGraph (pushGraph α) = (q.left.residueDegree (genericPoint R.carrier) : ℚ) • α := by
  obtain ⟨β, hβ⟩ := betti_descends_of_simplicial_model D m f a eP eQ hprojection haction α hα
  rw [← hβ]
  exact graph_resolution_quotient_trace p q f r hsquare hpp hq hres hη m n hpDim hwDim hrDim β

#print axioms betti_descends_of_simplicial_model
#print axioms invariant_graph_trace_of_simplicial_model

end

end Mumford.Betti
