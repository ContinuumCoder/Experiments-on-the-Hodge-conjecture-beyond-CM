import MumfordUpstream.CMProductReplay
import MumfordUpstream.CMHodgePower

/-! # Actual rational cycles on powers from the verified CM product model -/

namespace Mumford.CMHodgeProduct

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication CMAbelianVariety.CM WeightOne.CM
open Mumford.AbelianProducts Mumford.CMProductReplay

noncomputable section

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev Pow (A : AbelianVariety) (r : ℕ) := finiteProduct r (fun _ => A)

/-- The checked rank-one product data gives the pinned geometric CM
predicate on the same abelian variety and the same rational H¹. -/
theorem hasCMH1_of_model (A : AbelianVariety) (H : WeightOneHodgeStructure (H1 A))
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (M : HodgeProduct H) : A.HasCMH1 :=
  hasCMH1_of_fieldProduct M.K A H h₁ h₂ M.comparison M.hodge

/-- The original CM theorem gives actual cycle witnesses in every degree
on all positive powers of a variety with the checked regular model. -/
theorem power_cycles_of_model (A : AbelianVariety) (r : ℕ)
    (H : WeightOneHodgeStructure (H1 A)) (J : WeightOneHodgeStructure (H1 (Pow A r)))
    (h₁ : H.holomorphic = A.h1Holomorphic)
    (j₁ : J.holomorphic = (Pow A r).h1Holomorphic) (j₂ : J.antiholomorphic = (Pow A r).h1Antiholomorphic)
    (M : HodgeProduct H) (p : ℕ) (a : (Pow A r).variety.rationalCohomology (p+p))
    (hClass : (Pow A r).variety.IsRationalHodgeClass p a) :
    ∃ z : RationalDimensionCycle (Pow A r).variety p, (Pow A r).variety.rationalCycleClass p z = a := by
  obtain ⟨N⟩ := power_has_model A r H J h₁ j₁ M
  exact cycle_of_fieldProduct N.K (Pow A r) J j₁ j₂ N.comparison N.hodge p a hClass

#print axioms hasCMH1_of_model
#print axioms power_cycles_of_model

end

end Mumford.CMHodgeProduct
