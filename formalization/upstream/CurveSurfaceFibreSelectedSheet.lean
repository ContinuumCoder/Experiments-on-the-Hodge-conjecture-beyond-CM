import MumfordUpstream.CurveSurfacePlacedFibreCoefficient
import MumfordUpstream.CurveCoverCoefficientSheet

/-! The coefficient morphism of a surface family takes a unit vector
of the finite covering fibre to its individual cycle class. -/

namespace MumfordUpstream.CurveSurfaceFibreSelectedSheet

open CategoryTheory Limits TopologicalSpace TopCat.Presheaf HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.FiberBettiStalk
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.CurveSurfaceDerivedFibreCoefficient MumfordUpstream.CurveSurfaceBettiPresheaf
open MumfordUpstream.CurveSurfacePlacedFibreCoefficient MumfordUpstream.CurveCoverCoefficientSheet
open MumfordUpstream.CurveSurfaceActionFiber
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverTraceBaseChange
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev T {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget R S ⋙ stalkFunctor R s
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f) (s : S)

/-- Restrict the map to the covering curve to the two actual fibres. -/
def surfaceFibreCurveProjection : fiberSpace (p ≫ f) s ⟶ fiberSpace g s :=
  TopCat.ofHom ⟨fun x => ⟨q x.val,(congrArg (fun v : E ⟶ S => v x.val) h).trans x.property⟩,
    (q.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private abbrev π := fiberProjection (p := p) f s
private abbrev k := surfaceFibreCurveProjection f q g h s
private abbrev i : fiberSpace (p ≫ f) s ⟶ E := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
private abbrev pull {D F : TopCat.{0}} (u : D ⟶ F) (n : ℕ) :=
  Functor.singularCohomologyPullback Q u n

variable [DiscreteTopology (fiberSpace g s)] (c : fiberSpace g s)
  (j : fiberSpace f s ⟶ fiberSpace (p ≫ f) s)
  (hj : j ≫ π f s = 𝟙 _)
  (hc : ∀ x, k f q g h s (j x) = c)
  (hUnique : ∀ x e, π f s e = x → k f q g h s e = c → e = j x)

include hj hc hUnique in
/-- The selected sheet contributes the actual restricted class once. -/
theorem surfaceBettiFibreAction_sheetIndicator
    (γ : Basic.singularCohomology Q E 4) :
    surfaceBettiFibreAction P f q g h s γ 0 (sheetIndicatorClass c) = pull (j ≫ i f s) 4 γ := by
  have h' := traceClass_cup_sheetIndicator (fiberCover P f s) (k f q g h s) c j hj hc hUnique (pull (i f s) 4 γ)
  exact h'.trans (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q j (i f s) 4).symm γ)

variable [T2Space C] (hg : IsClosedMap g) (hfin : ∀ z : S, (g ⁻¹' ({z} : Set S)).Finite)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  (IX : InjectiveResolution (constantRationalSheaf X)) (IC : InjectiveResolution (constantRationalSheaf C))
  (γ : cochainCocycles (K E) 4)

private abbrev u := actionDerived P f q g h γ.val ((mem_cochainCocycles_iff _ _ _).mp γ.property) IC IX

include c hj hc hUnique in
/-- The actual sheaf coefficient contains the class of the selected
geometric sheet. The only cohomological choice is the unit vector of
its finite discrete degree-zero Betti group. -/
theorem exists_stalk_preimage_of_surfaceSheet_of_surjective
    (hSrc : Function.Surjective (sourceToFibre g IC s)) :
    ∃ x : (T s).obj ((rationalSheafPushforward g).obj (constantRationalSheaf C)),
      targetToFibre f IX s ((T s).map (finiteCoverSurfaceCoefficient g hg hfin (u P f q g h IX IC γ)) x) =
        pull (j ≫ i f s) 4 (cochainClass _ 4 γ) := by
  let v := (T s).map (finiteCoverCoefficientPlacementIso g hg hfin).hom ≫ sourceToFibre g IC s
  have hv : Function.Surjective v := hSrc.comp
    (ConcreteCategory.bijective_of_isIso ((T s).mapIso (finiteCoverCoefficientPlacementIso g hg hfin)).hom).2
  obtain ⟨x,hx⟩ := hv (sheetIndicatorClass c)
  refine ⟨x,?_⟩
  have h' := ConcreteCategory.congr_hom
    (finiteCoverSurfaceCoefficient_restrict_fibre g hg hfin P f q h γ IX IC s) x
  change targetToFibre f IX s ((T s).map (finiteCoverSurfaceCoefficient g hg hfin (u P f q g h IX IC γ)) x) =
    surfaceBettiFibreAction P f q g h s (cochainClass _ 4 γ) 0 (v x) at h'
  rw [h',hx]
  exact surfaceBettiFibreAction_sheetIndicator P f q g h s c j hj hc hUnique (cochainClass _ 4 γ)

include c hj hc hUnique in
theorem exists_stalk_preimage_of_surfaceSheet
    (hBasis : ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S) (hs : s ∈ U), U ≤ V ∧
      Nonempty (ProductChart g s U hs)) :
    ∃ x : (T s).obj ((rationalSheafPushforward g).obj (constantRationalSheaf C)),
      targetToFibre f IX s ((T s).map (finiteCoverSurfaceCoefficient g hg hfin (u P f q g h IX IC γ)) x) =
        pull (j ≫ i f s) 4 (cochainClass _ 4 γ) := by
  let : IsIso (sourceToFibre g IC s) := sourceToFibre_isIso g IC s hBasis
  exact exists_stalk_preimage_of_surfaceSheet_of_surjective P f q g h s c j hj hc hUnique hg hfin IX IC γ
    (ConcreteCategory.bijective_of_isIso (sourceToFibre g IC s)).2

#print axioms surfaceBettiFibreAction_sheetIndicator
#print axioms exists_stalk_preimage_of_surfaceSheet
#print axioms exists_stalk_preimage_of_surfaceSheet_of_surjective

end
end MumfordUpstream.CurveSurfaceFibreSelectedSheet
