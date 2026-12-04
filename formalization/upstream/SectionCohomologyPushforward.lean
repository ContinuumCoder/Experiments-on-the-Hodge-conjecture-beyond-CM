import OAI.AlgebraicGeometry.ComplexMultiplication.CMCanonicalSectionCycles
import MumfordUpstream.SectionCohomologyNaturality
import OAI.AlgebraicTopology.Support.SectionRestrictionCone

/-! # Cohomology classes of sections under homeomorphic pushforward -/

namespace MumfordUpstream.SectionCohomologyPushforward

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat
open OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf
open OAI.AlgebraicGeometry.ComplexMultiplication

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

private def pushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) : ASh X ≌ ASh Y :=
  CategoryTheory.Equivalence.mk (TopCat.Sheaf.pushforward Ab e.hom)
    (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))

variable {X Y : TopCat.{0}} (e : X ≅ Y)

private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
local instance : (P e).IsEquivalence := (pushforwardEquivalence e).isEquivalence_functor

/-- Homeomorphic pushforward identifies the cohomology sheaf of the
pushed complex with the pushforward of the original cohomology sheaf. -/
def pushforwardCohomologyIso (K : CochainComplex (ASh X) ℤ) (n : ℤ) :
    (((P e).mapHomologicalComplex (.up ℤ)).obj K).homology n ≅
      (P e).obj (K.homology n) := (K.sc n).mapHomologyIso (P e)

/-- Under homeomorphic pushforward, evaluating the cohomology class of a
cocycle section is the original class map on the inverse-image open. -/
theorem sectionCohomologyToSheafSection_pushforward
    (K : CochainComplex (ASh X) ℤ) (n : ℤ) (U : Opens Y) :
    sectionCohomologyToSheafSection Y (((P e).mapHomologicalComplex (.up ℤ)).obj K) n U ≫
      (pushforwardCohomologyIso e K n).hom.hom.app (op U) =
    sectionCohomologyToSheafSection X K n ((Opens.map e.hom).obj U) := by
  let G := P e
  let L := (G.mapHomologicalComplex (.up ℤ)).obj K
  let V := (Opens.map e.hom).obj U
  let C := ((supportEvaluation X V).mapHomologicalComplex (.up ℤ)).obj K
  let b := (K.sc n).mapCyclesIso G
  let t := pushforwardCohomologyIso e K n
  let a := CMCanonicalSectionCycles.openSectionCycleComparison Y L n U
  let c := CMCanonicalSectionCycles.openSectionCycleComparison X K n V
  have hc : a ≫ b.hom.hom.app (op U) = c := by
    let i := (K.iCycles n).hom.app (op V)
    let F := supportEvaluation X V
    have : PreservesFiniteLimits F := by
      change PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X) Ab ⋙
        (evaluation (Opens X)ᵒᵖ Ab).obj (op V))
      let T := sheafToPresheaf (Opens.grothendieckTopology X) Ab
      let : PreservesFiniteLimits T :=
        CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits
      exact comp_preservesFiniteLimits _ _
    have : Mono i := by change Mono (F.map (K.iCycles n)); infer_instance
    apply (cancel_mono i).mp
    have hG : b.hom.hom.app (op U) ≫ i = (L.iCycles n).hom.app (op U) := by
      simpa only [NatTrans.comp_app] using! congrArg (fun f => f.hom.app (op U))
        (ShortComplex.mapCyclesIso_hom_iCycles (K.sc n) G)
    have hY : a ≫ (L.iCycles n).hom.app (op U) = C.iCycles n :=
      CMCanonicalSectionCycles.openSectionCycleComparison_iCycles Y L n U
    have hX : c ≫ i = C.iCycles n :=
      CMCanonicalSectionCycles.openSectionCycleComparison_iCycles X K n V
    rw [Category.assoc, hG, hY, hX]
  have hp : (L.homologyπ n).hom.app (op U) ≫ t.hom.hom.app (op U) =
      b.hom.hom.app (op U) ≫ (K.homologyπ n).hom.app (op V) := by
    simpa only [NatTrans.comp_app] using! congrArg (fun f => f.hom.app (op U))
      (HomologyFunctorCoherence.homologyComparison_cycles (K.sc n) G)
  let x := sectionCohomologyToSheafSection Y L n U
  let y := sectionCohomologyToSheafSection X K n V
  have hY : C.homologyπ n ≫ x = a ≫ (L.homologyπ n).hom.app (op U) :=
    CMCanonicalSectionCycles.openSectionCohomology_cycles Y L n U
  have hX : C.homologyπ n ≫ y = c ≫ (K.homologyπ n).hom.app (op V) :=
    CMCanonicalSectionCycles.openSectionCohomology_cycles X K n V
  change x ≫ t.hom.hom.app (op U) = y
  apply (cancel_epi (C.homologyπ n)).mp
  rw [← Category.assoc, hY, Category.assoc, hp, ← Category.assoc, hc, hX]

/-- The objectwise section-cohomology comparison commutes with restrictions of opens. -/
theorem sectionCohomologyPresheafOnOpenIso_restriction (X : TopCat.{0})
    (K : CochainComplex (ASh X) ℤ) (n : ℤ) {U V : Opens X} (i : U ⟶ V) :
    homologyMap (sectionComplexRestriction X (.up ℤ) K i) n ≫
        (sectionCohomologyPresheafOnOpenIso X K n U).hom =
      (sectionCohomologyPresheafOnOpenIso X K n V).hom ≫
        (sectionCohomologyPresheaf X K n).map i.op := by
  let T := ((TopCat.Sheaf.forget Ab X).mapHomologicalComplex (.up ℤ)).obj K
  let F := (evaluation (Opens X)ᵒᵖ Ab).obj (op V)
  let G := (evaluation (Opens X)ᵒᵖ Ab).obj (op U)
  let τ : F ⟶ G := (evaluation (Opens X)ᵒᵖ Ab).map i.op
  let : F.Additive := ⟨by intros; rfl⟩
  let : G.Additive := ⟨by intros; rfl⟩
  let : PreservesFiniteLimits F := inferInstanceAs
    (PreservesFiniteLimits ((evaluation (Opens X)ᵒᵖ Ab).obj (op V)))
  let : PreservesFiniteColimits F := inferInstanceAs
    (PreservesFiniteColimits ((evaluation (Opens X)ᵒᵖ Ab).obj (op V)))
  let : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits ((evaluation (Opens X)ᵒᵖ Ab).obj (op U)))
  let : PreservesFiniteColimits G := inferInstanceAs
    (PreservesFiniteColimits ((evaluation (Opens X)ᵒᵖ Ab).obj (op U)))
  let : F.PreservesHomology := inferInstance
  let : G.PreservesHomology := inferInstance
  exact HomologyFunctorCoherence.homologyComparison_natTrans (T.sc n) F G τ

#print axioms sectionCohomologyToSheafSection_pushforward
#print axioms sectionCohomologyPresheafOnOpenIso_restriction

end

end MumfordUpstream.SectionCohomologyPushforward
