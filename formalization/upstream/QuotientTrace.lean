import MumfordUpstream.BirationalPushPull

/-! # Betti trace for the common graph resolution

The quotient may be singular. Its Betti cohomology is that of the actual
complex-point space of its scheme. Pushforward is used on the smooth
projective source and resolution. The hypothesis specifying a class
pulled back from the quotient exposes the finite quotient transfer input
in §2.1.
-/

namespace Mumford.Betti

noncomputable section

open CategoryTheory Opposite
open AlgebraicGeometry OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Cycles.Functoriality

theorem schemeBettiMap_comp {X Y Z : Over Foundations.Scheme.ProjectiveSpace.complexBase}
    (f : X ⟶ Y) (g : Y ⟶ Z) (m : ℕ) :
    schemeBettiMap (ModuleCat.of ℚ ℚ) m (f ≫ g) =
      schemeBettiMap (ModuleCat.of ℚ ℚ) m g ≫ schemeBettiMap (ModuleCat.of ℚ ℚ) m f := by
  exact (schemeBettiFunctor (ModuleCat.of ℚ ℚ) m).map_comp g.op f.op

/-- The two graph actions compose to the degree on classes coming from
the quotient. Here `p` has degree one and `q` is generically of the
quotient degree, with no étaleness hypothesis on the branch strata. -/
theorem graph_resolution_quotient_trace {P W R : Variety}
    {Q : Over Foundations.Scheme.ProjectiveSpace.complexBase}
    (p : R.toOver ⟶ P.toOver) (q : R.toOver ⟶ W.toOver)
    (f : P.toOver ⟶ Q) (r : W.toOver ⟶ Q) (hsquare : p ≫ f = q ≫ r)
    (hpp : IsProper p.left) (hq : IsProper q.left)
    (hres : UnitCap.Resolves p (Support.Construction.fullCycleSupport P))
    (hη : q.left (genericPoint R.carrier) = genericPoint W.carrier)
    (m n : ℕ) (hpDim : m + n = 2 * P.complexDimension)
    (hwDim : m + n = 2 * W.complexDimension) (hrDim : m + n = 2 * R.complexDimension)
    (β : schemeBetti (ModuleCat.of ℚ ℚ) Q m) :
    let α : P.rationalCohomology m := schemeBettiMap (ModuleCat.of ℚ ℚ) m f β
    let pushGraph := (pushforward q m m n hrDim hwDim).comp (pullback p m)
    let pullGraph := (pushforward p m m n hrDim hpDim).comp (pullback q m)
    pullGraph (pushGraph α) = (q.left.residueDegree (genericPoint R.carrier) : ℚ) • α := by
  let α : P.rationalCohomology m := schemeBettiMap (ModuleCat.of ℚ ℚ) m f β
  let γ : W.rationalCohomology m := schemeBettiMap (ModuleCat.of ℚ ℚ) m r β
  let d := (q.left.residueDegree (genericPoint R.carrier) : ℚ)
  have heq : pullback p m α = pullback q m γ := by
    change (schemeBettiMap (ModuleCat.of ℚ ℚ) m f ≫ schemeBettiMap (ModuleCat.of ℚ ℚ) m p) β =
      (schemeBettiMap (ModuleCat.of ℚ ℚ) m r ≫ schemeBettiMap (ModuleCat.of ℚ ℚ) m q) β
    rw [← schemeBettiMap_comp, ← schemeBettiMap_comp, hsquare]
  change pushforward p m m n hrDim hpDim
    (pullback q m (pushforward q m m n hrDim hwDim (pullback p m α))) = d • α
  calc
    _ = pushforward p m m n hrDim hpDim (pullback q m (d • γ)) := by
      rw [heq, pushforward_pullback_of_genericPoint q hq hη m n hrDim hwDim]
    _ = d • pushforward p m m n hrDim hpDim (pullback p m α) := by rw [map_smul, map_smul, ← heq]
    _ = d • α := by rw [pushforward_pullback_of_resolution p hpp hres m n hrDim hpDim]

end

#print axioms graph_resolution_quotient_trace

end Mumford.Betti
