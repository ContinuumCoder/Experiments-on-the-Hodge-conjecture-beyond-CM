import MumfordUpstream.CurveParabolicCompactLift
import MumfordUpstream.CurveDivisorLerayShift

/-! # The Gysin correction from a compact divisor model -/

namespace MumfordUpstream.CurveCompactDivisorGysin

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting
open Mumford.RationalLerayEdgeNaturality Mumford.SingleDegreeNormalization
open MumfordUpstream.CurvePureLerayLayer MumfordUpstream.CurveDivisorLerayShift
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.CurveParabolicCompactLift
open MumfordUpstream.CurveCompactParabolicLeray MumfordUpstream.DerivedRestrictionTruncation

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

private abbrev lower {S : TopCat.{0}} (q : ℤ) (K : D S) := ((t S).truncLT (q + 1)).obj K

private theorem singleLayerAction {S : TopCat.{0}} (q : ℤ) (F : RationalSheaves S) (K : D S)
    (d : (s S q).obj F ⟶ K) (x : rationalSheafCohomology S 1 F) :
    ∃ y : (H S (q + 1)).obj (lower q K),
      firstStepInclusion K (q + 1) y = (H S (q + 1)).map d ((placedCohomologyIso S q (q + 1) 1 (by omega)).inv.app F x) ∧
      (firstStepToDegreeOne S q).app K y =
        sheafCohomologyMap ((singleCohomologyIso (RationalSheaves S) q).inv.app F ≫ (h S q).map d) 1 x := by
  let J := (s S q).obj F
  let i := ((t S).truncLTι (q + 1)).app J
  let : IsIso i := ((t S).isLE_iff_isIso_truncLTι_app q (q + 1) rfl J).mp inferInstance
  let Hn := H S (q + 1)
  let c := Hn.mapIso (asIso i)
  let p := (placedCohomologyIso S q (q + 1) 1 (by omega)).app F
  let z := c.inv (p.inv x)
  let u := Hn.map (((t S).truncLT (q + 1)).map d)
  have hz : c.hom z = p.inv x := ConcreteCategory.congr_hom c.inv_hom_id (p.inv x)
  refine ⟨u z, ?_, ?_⟩
  · have hc := congrArg Hn.map (((t S).truncLTι (q + 1)).naturality d)
    simp only [Functor.map_comp] at hc
    have hy := ConcreteCategory.congr_hom hc z
    change firstStepInclusion K (q + 1) (u z) = Hn.map d (c.hom z) at hy
    rw [hz] at hy
    exact hy
  · have hy := ConcreteCategory.congr_hom (placedMap_firstLeray q F K d) z
    let b := (singleCohomologyIso (RationalSheaves S) q).inv.app F ≫ (h S q).map d
    change (firstStepToDegreeOne S q).app K (u z) = sheafCohomologyMap b 1 (p.hom (c.hom z)) at hy
    have hp : p.hom (p.inv x) = x := ConcreteCategory.congr_hom p.inv_hom_id x
    rw [hz, hp] at hy
    exact hy

variable {S B : TopCat.{0}} (j : S ⟶ B)
  (G : RationalSheaves B ⥤ RationalSheaves S) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (a : G ⊣ rationalSheafPushforward j) (ha : IsIso a.counit)
  {P : D B} {K L : D S} (e : G.rightDerivedFunctorPlus.obj P ≅ K)

private abbrev F := (h S 2).obj K
private abbrev J := (s S 2).obj (F (K := K))
private abbrev T := ((t B).truncLE 2).obj ((derivedRationalPushforward j).obj (J (K := K)))

variable (m : T j (K := K) ⟶ P) (u : K⟦(-2 : ℤ)⟧ ⟶ L)

/-- The restriction of the strict-support map on the degree-two layer. -/
def compactDivisorLocalLayer : J (K := K) ⟶ K :=
  (restrictLowerDerivedImageIso G (rationalSheafPushforward j) a ha 2 (J (K := K))).inv ≫
    G.rightDerivedFunctorPlus.map m ≫ e.hom

private abbrev D₄ := (divisorSourcePlacement (F (K := K))).inv ≫
  (compactDivisorLocalLayer j G a ha e m)⟦(-2 : ℤ)⟧' ≫ u

/-- The coefficient map of the degree-two native Gysin operation,
computed by the actual localized divisor summand. -/
def compactDivisorGysinCoefficient : F (K := K) ⟶ (h S 4).obj L :=
  (singleCohomologyIso (RationalSheaves S) 4).inv.app (F (K := K)) ≫ (h S 4).map (D₄ j G a ha e m u)

/-- The divisor coefficient map has the usual source of the native
degree-two action, with an invertible identification of that source. -/
theorem compactDivisorGysinCoefficient_factors
    (hm : (singleCohomologyIso (RationalSheaves S) 2).inv.app (F (K := K)) ≫
      (h S 2).map (compactDivisorLocalLayer j G a ha e m) = 𝟙 _) :
    ∃ c : F (K := K) ≅ (h S 4).obj (K⟦(-2 : ℤ)⟧),
      compactDivisorGysinCoefficient j G a ha e m u = c.hom ≫ (h S 4).map u := by
  let F₂ := F (K := K)
  let d := compactDivisorLocalLayer j G a ha e m
  let r := (singleCohomologyIso (RationalSheaves S) 2).app F₂
  let r' := (singleCohomologyIso (RationalSheaves S) 4).app F₂
  let b := ((h S 0).shiftIso (-2 : ℤ) 4 2 (by decide))
  let c := (divisorSourcePlacement F₂).symm
  let D := h S 4
  have hd : (h S 2).map d = r.hom := by
    apply (cancel_epi r.inv).mp
    exact hm.trans r.inv_hom_id.symm
  have hinv : IsIso ((h S 2).map d) := by rw [hd]; infer_instance
  have hn : D.map (d⟦(-2 : ℤ)⟧') ≫ b.hom.app K = b.hom.app (J (K := K)) ≫ (h S 2).map d :=
    b.hom.naturality d
  have hinv' : IsIso (D.map (d⟦(-2 : ℤ)⟧')) := by
    apply (isIso_comp_right_iff _ (b.hom.app K)).mp
    rw [hn]
    infer_instance
  let E := r'.symm ≪≫ D.mapIso c ≪≫ asIso (D.map (d⟦(-2 : ℤ)⟧'))
  refine ⟨E, ?_⟩
  change r'.inv ≫ D.map (c.hom ≫ d⟦(-2 : ℤ)⟧' ≫ u) =
    (r'.inv ≫ (D.map c.hom ≫ D.map (d⟦(-2 : ℤ)⟧'))) ≫ D.map u
  simp only [D.map_comp, Category.assoc]

/-- A parabolic class of the divisor coefficients lifts to a compact
degree-three class, whose native Gysin image has the required first Leray class. -/
theorem compactDivisorGysin_firstLeray
    (hm : (singleCohomologyIso (RationalSheaves S) 2).inv.app (F (K := K)) ≫
      (h S 2).map (compactDivisorLocalLayer j G a ha e m) = 𝟙 _)
    (hAff : IsIso ((firstStepToDegreeOne S 2).app K))
    (x : rationalSheafCohomology S 1 (F (K := K))) (hx : x ∈ parabolicImage j (F (K := K))) :
    ∃ (z : (H B 3).obj P) (w : (H S 5).obj (lower 4 L)),
      firstStepInclusion L 5 w = shiftedCohomologyMap 2 3 u (derivedRestriction j G a 3 e.hom z) ∧
      (firstStepToDegreeOne S 4).app L w = sheafCohomologyMap (compactDivisorGysinCoefficient j G a ha e m u) 1 x := by
  let d := compactDivisorLocalLayer j G a ha e m
  obtain ⟨z, w₀, hz, hw₀⟩ := compactLift_of_parabolicLayer j G a ha 2 e m hm x hx
  obtain ⟨w₁, hw₁, hcoef⟩ := singleLayerAction 2 (F (K := K)) K d x
  change _ = sheafCohomologyMap ((singleCohomologyIso (RationalSheaves S) 2).inv.app (F (K := K)) ≫
    (h S 2).map d) 1 x at hcoef
  rw [show (singleCohomologyIso (RationalSheaves S) 2).inv.app (F (K := K)) ≫ (h S 2).map d = 𝟙 _ from hm] at hcoef
  let H₁ := s S 0 ⋙ H S 1
  change (firstStepToDegreeOne S 2).app K w₁ = H₁.map (𝟙 _) x at hcoef
  rw [H₁.map_id] at hcoef
  have hinj := (ConcreteCategory.bijective_of_isIso ((firstStepToDegreeOne S 2).app K)).injective
  have hw : w₀ = w₁ := hinj (hw₀.trans hcoef.symm)
  obtain ⟨w, ht, hc⟩ := singleLayerAction 4 (F (K := K)) L (D₄ j G a ha e m u) x
  refine ⟨z, w, ?_, hc⟩
  rw [hw, hw₁] at hz
  have hh := ConcreteCategory.congr_hom (placedDivisorAction_total (F (K := K)) d u) x
  change firstStepInclusion L 5 w = (H S 5).map (D₄ j G a ha e m u)
    ((placedCohomologyIso S 4 5 1 (by decide)).inv.app (F (K := K)) x) at ht
  change derivedRestriction j G a 3 e.hom z = (H S 3).map d
    ((placedCohomologyIso S 2 3 1 (by decide)).inv.app (F (K := K)) x) at hz
  rw [ht, hz]
  exact hh

#print axioms compactDivisorGysin_firstLeray
#print axioms compactDivisorGysinCoefficient_factors

end

end MumfordUpstream.CurveCompactDivisorGysin
