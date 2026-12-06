import MumfordUpstream.CurvePureLerayLayer
import MumfordUpstream.CurveCompactCoverAffine
import MumfordUpstream.DerivedRestrictionTruncation

/-! # From a compact strict-support summand to the open first Leray term -/

namespace MumfordUpstream.CurveParabolicCompactLift

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.RationalLerayEdgeNaturality Mumford.SingleDegreeNormalization
open MumfordUpstream.CurvePureLerayLayer MumfordUpstream.CurveParabolicLerayShift
open MumfordUpstream.CurveCompactParabolicLeray MumfordUpstream.CurveCoverCompactImage
open MumfordUpstream.CurveCompactCoverAffine
open MumfordUpstream.DerivedRestrictionAdjunction MumfordUpstream.DerivedRestrictionTruncation
open MumfordUpstream.DerivedExactTruncation
open MumfordUpstream.DerivedExactTruncationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance {S B : TopCat.{0}} (j : S ⟶ B) : (rationalSheafPushforward j).Additive where map_add := rfl

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev s (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (RationalSheaves S)

variable {S B : TopCat.{0}} (j : S ⟶ B)
  (G : RationalSheaves B ⥤ RationalSheaves S) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (a : G ⊣ rationalSheafPushforward j) (ha : IsIso a.counit)

private abbrev R := G.rightDerivedFunctorPlus
private abbrev J := derivedRationalPushforward j
private abbrev A := exactLeftDerivedAdjunction G (rationalSheafPushforward j) a
private abbrev T (q : ℤ) (M : D S) := ((t B).truncLE q).obj ((J j).obj M)
private abbrev ι (q : ℤ) (M : D S) := ((t B).truncLEι q).app ((J j).obj M)
private abbrev eT (q : ℤ) (M : D S) [M.IsLE q] :=
  restrictLowerDerivedImageIso G (rationalSheafPushforward j) a ha q M

/-- A compact map from the strict-support extension restricts to the
actual first Leray step with exactly its induced map on coefficient sheaves. -/
theorem compactLift_of_parabolicLayer (q : ℤ) {P : D B} {K : D S} (e : (R G).obj P ≅ K)
    (m : T j q ((s S q).obj ((h S q).obj K)) ⟶ P)
    (hm : (singleCohomologyIso (RationalSheaves S) q).inv.app ((h S q).obj K) ≫
      (h S q).map ((eT j G a ha q ((s S q).obj ((h S q).obj K))).inv ≫ (R G).map m ≫ e.hom) = 𝟙 _)
    (x : rationalSheafCohomology S 1 ((h S q).obj K)) (hx : x ∈ parabolicImage j ((h S q).obj K)) :
    ∃ (z : (H B (q + 1)).obj P) (w : (H S (q + 1)).obj (((t S).truncLT (q + 1)).obj K)),
      derivedRestriction j G a (q + 1) e.hom z = firstStepInclusion K (q + 1) w ∧
      (firstStepToDegreeOne S q).app K w = x := by
  let F := (h S q).obj K
  let M := (s S q).obj F
  let E := eT j G a ha q M
  let Δ := A j G a
  let d : M ⟶ K := E.inv ≫ (R G).map m ≫ e.hom
  let p := placedCohomologyIso S q (q + 1) 1 (by omega)
  let G₀ := H S (q + 1)
  let H₀ := H B (q + 1)
  let z₀ := ((t S).truncLTι (q + 1)).app M
  let : IsIso z₀ := ((t S).isLE_iff_isIso_truncLTι_app q (q + 1) rfl M).mp inferInstance
  let P₀ := G₀.mapIso (asIso z₀)
  have hx' : (p.inv.app F) x ∈ (parabolicLayerInclusion j q (q + 1) M).hom.range := by
    have hp := map_parabolicLayerImage_eq j q F
    rw [← hp] at hx
    obtain ⟨v, hv, he⟩ := hx
    have hs := parabolicLayerCohomologyShiftIso_eq_placed j q F
    have he' : p.hom.app F v = x := (congrArg (fun u => u v) hs).symm.trans he
    have hpv : p.inv.app F x = v := by
      rw [← he']
      exact ConcreteCategory.congr_hom (Iso.hom_inv_id_app p F) v
    exact hpv.symm ▸ hv
  obtain ⟨z₁, hz₁⟩ := hx'
  let w₀ := P₀.inv (p.inv.app F x)
  let w := G₀.map (((t S).truncLT (q + 1)).map d) w₀
  have hw₀ : P₀.hom w₀ = p.inv.app F x := ConcreteCategory.congr_hom P₀.inv_hom_id _
  have hE : Δ.homEquiv (T j q M) M E.hom = ι j q M := by
    apply (Δ.homEquiv (T j q M) M).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
    exact restrictLowerDerivedImageIso_hom G (rationalSheafPushforward j) a ha q M
  have hD : (R G).map m ≫ e.hom = E.hom ≫ d := by
    change _ = E.hom ≫ E.inv ≫ (R G).map m ≫ e.hom
    rw [E.hom_inv_id_assoc]
  have hm' : m ≫ Δ.homEquiv P K e.hom = ι j q M ≫ (J j).map d := by
    rw [← Δ.homEquiv_naturality_left m e.hom, hD, Δ.homEquiv_naturality_right E.hom d, hE]
  have hnat : H₀.map ((J j).map d) ≫ (hypercohomology_pushforwardIso j (q + 1) K).hom =
      (hypercohomology_pushforwardIso j (q + 1) M).hom ≫ G₀.map d := by
    let V := DerivedCategory.Plus.homologyFunctor Q (q + 1)
    have hp₀ := congrArg V.map ((derivedSections_pushforwardIso j).hom.naturality d)
    simp only [Functor.map_comp] at hp₀
    exact hp₀
  have hloc : H₀.map m ≫ derivedRestriction j G a (q + 1) e.hom =
      parabolicLayerInclusion j q (q + 1) M ≫ G₀.map d := by
    change H₀.map m ≫ H₀.map (Δ.homEquiv P K e.hom) ≫ (hypercohomology_pushforwardIso j (q + 1) K).hom =
      (H₀.map (ι j q M) ≫ (hypercohomology_pushforwardIso j (q + 1) M).hom) ≫ G₀.map d
    rw [← H₀.map_comp_assoc, hm', H₀.map_comp, Category.assoc, hnat, Category.assoc]
  refine ⟨H₀.map m z₁, w, ?_, ?_⟩
  · have hl := ConcreteCategory.congr_hom hloc z₁
    change derivedRestriction j G a (q + 1) e.hom (H₀.map m z₁) =
      G₀.map d (parabolicLayerInclusion j q (q + 1) M z₁) at hl
    rw [hl, show parabolicLayerInclusion j q (q + 1) M z₁ = p.inv.app F x from hz₁]
    have hN := congrArg G₀.map (((t S).truncLTι (q + 1)).naturality d)
    simp only [Functor.map_comp] at hN
    have hW := ConcreteCategory.congr_hom hN w₀
    change firstStepInclusion K (q + 1) w = G₀.map d (P₀.hom w₀) at hW
    rw [hw₀] at hW
    exact hW.symm
  · have Hq := ConcreteCategory.congr_hom (placedMap_firstLeray q F K d) w₀
    change (firstStepToDegreeOne S q).app K w =
      Mumford.CurveSheafLifting.sheafCohomologyMap
        ((singleCohomologyIso (RationalSheaves S) q).inv.app F ≫ (h S q).map d) 1
        (p.hom.app F (P₀.hom w₀)) at Hq
    rw [hw₀, show (singleCohomologyIso (RationalSheaves S) q).inv.app F ≫ (h S q).map d = 𝟙 F from hm] at Hq
    have hpi : p.hom.app F (p.inv.app F x) = x := ConcreteCategory.congr_hom (Iso.inv_hom_id_app p F) x
    rw [hpi] at Hq
    let K₁ := (s S 0) ⋙ H S 1
    change (firstStepToDegreeOne S q).app K w = K₁.map (𝟙 F) x at Hq
    rw [K₁.map_id] at Hq
    exact Hq

#print axioms compactLift_of_parabolicLayer

end

end MumfordUpstream.CurveParabolicCompactLift
