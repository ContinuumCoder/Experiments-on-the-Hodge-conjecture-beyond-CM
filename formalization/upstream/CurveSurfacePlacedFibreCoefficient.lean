import MumfordUpstream.CurveSurfaceDerivedFibreCoefficient
import MumfordUpstream.CurveFiniteSurfaceLeray

/-! The actual finite-cover coefficient used in the compact Leray
correction is normalized on the genuine fibre of the cover. -/

namespace MumfordUpstream.CurveSurfacePlacedFibreCoefficient

open CategoryTheory Limits TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveLerayShift
open Mumford.SingleDegreeNormalization Mumford.FiniteDirectImage Mumford.FiberBettiStalk
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.CurveFamilyDerivedAction
open MumfordUpstream.CurveCoverOpenNormalization
open MumfordUpstream.CurveSurfaceDerivedFibreCoefficient MumfordUpstream.CurveSurfaceBettiPresheaf
open MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev H (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4
private abbrev T {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget R S ⋙ stalkFunctor R s
private abbrev M {C S : TopCat.{0}} (g : C ⟶ S) := (rationalSheafPushforward g).obj (constantRationalSheaf C)
private abbrev σ (S : TopCat.{0}) := (DerivedCategory.Plus.singleFunctors (RationalSheaves S)).shiftIso
  (-4 : ℤ) 4 0 (by decide)

variable {C S : TopCat.{0}} [T2Space C] (g : C ⟶ S)
  (hg : IsClosedMap g) (hfin : ∀ s : S, (g ⁻¹' ({s} : Set S)).Finite)

/-- The source coefficient sheaf is the degree-four cohomology of the
same shifted derived direct image used by the ordinary action. -/
def finiteCoverCoefficientPlacementIso : M g ≅ (H S).obj ((directImageConstant g)⟦(-4 : ℤ)⟧) :=
  (singleCohomologyIso (RationalSheaves S) 4).symm.app (M g) ≪≫
    (H S).mapIso ((σ S).symm.app (M g)) ≪≫
    (H S).mapIso ((shiftFunctor (D S) (-4 : ℤ)).mapIso (finiteCoverSingleIso g hg hfin).symm)

/-- No additional scalar or projection is present in the coefficient map
used by the compact Leray correction. -/
theorem finiteCoverSurfaceCoefficient_placement {L : D S} (u : (directImageConstant g)⟦(-4 : ℤ)⟧ ⟶ L) :
    finiteCoverSurfaceCoefficient g hg hfin u = (finiteCoverCoefficientPlacementIso g hg hfin).hom ≫ (H S).map u := by
  let a := (singleCohomologyIso (RationalSheaves S) 4).inv.app (M g)
  let b := (σ S).inv.app (M g)
  let c := (shiftFunctor (D S) (-4 : ℤ)).map (finiteCoverSingleIso g hg hfin).inv
  change a ≫ (H S).map (b ≫ c ≫ u) = (a ≫ (H S).map b ≫ (H S).map c) ≫ (H S).map u
  simp only [Functor.map_comp, Category.assoc]

variable {X E : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p) (f : X ⟶ S) (q : E ⟶ C)
  (h : q ≫ g = p ≫ f) (γ : cochainCocycles (K E) 4)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  (IX : InjectiveResolution (constantRationalSheaf X)) (IC : InjectiveResolution (constantRationalSheaf C))

private theorem hclosed : (K E).d 4 5 γ.val = 0 := (mem_cochainCocycles_iff _ _ _).mp γ.property

/-- The stalk map of the coefficient used by the actual Leray correction
is computed by the finite sheets of the actual geometric fibre. -/
theorem finiteCoverSurfaceCoefficient_restrict_fibre (s : S) :
    (T s).map (finiteCoverSurfaceCoefficient g hg hfin (actionDerived P f q g h γ.val (hclosed γ) IC IX)) ≫
        targetToFibre f IX s =
    (T s).map (finiteCoverCoefficientPlacementIso g hg hfin).hom ≫ sourceToFibre g IC s ≫
      surfaceBettiFibreAction P f q g h s (cochainClass _ 4 γ) 0 := by
  rw [finiteCoverSurfaceCoefficient_placement, Functor.map_comp, Category.assoc]
  exact congrArg (fun z => (T s).map (finiteCoverCoefficientPlacementIso g hg hfin).hom ≫ z)
    (actionDerived_restrict_fibre f IX P q g h γ IC s)

#print axioms finiteCoverSurfaceCoefficient_placement
#print axioms finiteCoverSurfaceCoefficient_restrict_fibre

end
end MumfordUpstream.CurveSurfacePlacedFibreCoefficient
