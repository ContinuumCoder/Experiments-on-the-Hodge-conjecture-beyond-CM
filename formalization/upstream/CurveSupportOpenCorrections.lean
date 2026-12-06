import MumfordUpstream.CurveDivisorCorrectionSum
import MumfordUpstream.CurveFiniteBoundaryGysinSum
import MumfordUpstream.CurveFiniteSurfaceResidual

/-! # The curve and divisor corrections remove the open class -/

namespace MumfordUpstream.CurveSupportOpenCorrections

open CategoryTheory Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting Mumford.DerivedOpenSupport
open Mumford.CurveConstantExtension Mumford.FiniteDirectImage
open Mumford.RationalLerayEdgeNaturality Mumford.SingleDegreeNormalization
open MumfordUpstream.CurveCompactParabolicLeray MumfordUpstream.CurveCompactDivisorGysin
open MumfordUpstream.CurveCoverCompactImage
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.CurveFiniteSurfaceResidual
open MumfordUpstream.CurveDivisorCorrectionSum MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.CurveFiniteBoundaryGysinSum

noncomputable section
open scoped BigOperators

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2950000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasFiniteBiproducts (RationalSheaves S) :=
  HasFiniteBiproducts.of_hasFiniteProducts
local instance {S B : TopCat.{0}} (j : S ⟶ B) : (rationalSheafPushforward j).Additive where map_add := rfl

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev s (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (RationalSheaves S)
private abbrev openSpace {B : TopCat.{0}} (V : Opens B) := (Opens.toTopCat B).obj V

variable {X B C E : TopCat.{0}} [T2Space C] [T2Space E] (f : X ⟶ B) (V : Opens B)
  (i : C ⟶ E) (ν : C ⟶ openSpace V) (νbar : E ⟶ B) (hcomm : i ≫ νbar = ν ≫ V.inclusion')
  (hi : Topology.IsOpenEmbedding i) (hc : HasConnectedPreimageBasis i)
  (hν : IsCoveringMap ν) (hfin : ∀ y : openSpace V, (ν ⁻¹' ({y} : Set (openSpace V))).Finite)
  (hbar : IsClosedMap νbar) (hbarfin : ∀ y : B, (νbar ⁻¹' ({y} : Set B)).Finite)

private abbrev S := openSpace V
private abbrev Y := (Opens.map f).obj V
private abbrev P₀ := directImageConstant f
private abbrev f₀ := restrictedMap f V
private abbrev K₀ := directImageConstant (f₀ f V)
private abbrev F₀ := (h (S V) 4).obj (K₀ f V)
private abbrev HF := (rationalSheafPushforward ν).obj (constantRationalSheaf C)
private abbrev Z := rationalSheafCohomology E 1 (constantRationalSheaf E)
private abbrev RC := restrictCohomology (Y f V).inclusion' (Y f V).isOpenEmbedding 5
private abbrev EY := hypercohomology_pushforwardIso (f₀ f V) 5 (constantRationalComplex (openSpace (Y f V)))
private abbrev EC := hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)
private abbrev L₂ (K : D (S V)) :=
  ((t B).truncLE 2).obj ((derivedRationalPushforward V.inclusion').obj ((s (S V) 2).obj ((h (S V) 2).obj K)))

omit [T2Space E] in
private theorem exists_curveAndDivisorCorrections_of_residual
    (curve : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    {L : RationalSheaves (S V)} (a : F₀ f V ⟶ L) (σ : L ⟶ HF V ν)
    (hσ : σ ≫ (finiteCoverSurfaceCoefficient ν (finiteCover_isClosedMap hν hfin) hfin curve ≫ a) = 𝟙 L)
    (G : RationalSheaves B ⥤ RationalSheaves (S V)) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : G ⊣ rationalSheafPushforward V.inclusion') (ha : IsIso adj.counit)
    {I : Type} [Fintype I] (P : I → D B) (K : I → D (S V)) (e : ∀ j, G.rightDerivedFunctorPlus.obj (P j) ≅ K j)
    (m : ∀ j, L₂ V (K j) ⟶ P j) (u : ∀ j, (K j)⟦(-2 : ℤ)⟧ ⟶ K₀ f V)
    (hm : ∀ j, (singleCohomologyIso (RationalSheaves (S V)) 2).inv.app ((h (S V) 2).obj (K j)) ≫
      (h (S V) 2).map (compactDivisorLocalLayer V.inclusion' G adj ha (e j) (m j)) = 𝟙 _)
    (hAff : ∀ j, IsIso ((firstStepToDegreeOne (S V) 2).app (K j)))
    (b : ∀ j, (h (S V) 2).obj (K j) ⟶ kernel a)
    (hb : ∀ j, b j ≫ kernel.ι a = compactDivisorGysinCoefficient V.inclusion' G adj ha (e j) (m j) (u j))
    (r : kernel a ⟶ ⨁ (fun j => (h (S V) 2).obj (K j))) (hr : r ≫ biproduct.desc b = 𝟙 _)
    (hAff₄ : IsIso ((firstStepToDegreeOne (S V) 4).app (K₀ f V)))
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (z : Z (E := E)) (w : (H (S V) 5).obj (((t (S V)).truncLT 5).obj (K₀ f V)))
    (hw :
      let corr : rationalSheafCohomology (openSpace (Y f V)) 5
          (constantRationalSheaf (openSpace (Y f V))) :=
        (EY f V).hom (shiftedCohomologyMap 4 1 curve ((EC V ν).inv (restrictCohomology i hi 1 z)))
      lerayStepOne (f₀ f V) 5 w = RC f V x - corr)
    (hw₀ : sheafCohomologyMap a 1 ((firstStepToDegreeOne (S V) 4).app (K₀ f V) w) = 0)
    (hwp : ((firstStepToDegreeOne (S V) 4).app (K₀ f V)) w ∈ parabolicImage V.inclusion' (F₀ f V)) :
    ∃ d : ∀ j, (H B 3).obj (P j),
      let a₀ : (H (S V) 5).obj (K₀ f V) :=
        shiftedCohomologyMap 4 1 curve ((EC V ν).inv (restrictCohomology i hi 1 z))
      let a₁ : (H (S V) 5).obj (K₀ f V) :=
        ∑ j, shiftedCohomologyMap 2 3 (u j) (derivedRestriction V.inclusion' G adj 3 (e j).hom (d j))
      RC f V x = (EY f V).hom (a₀ + a₁) := by
  let T := finiteCoverSurfaceCoefficient ν (finiteCover_isClosedMap hν hfin) hfin curve
  have hSplit : (σ ≫ T) ≫ a = 𝟙 L := (Category.assoc _ _ _).trans hσ
  obtain ⟨d, hd⟩ := exists_compactDivisorGysinSum V.inclusion' G adj ha a (σ ≫ T) hSplit P K e m u
    hm hAff b hb r hr hAff₄ w hwp hw₀
  refine ⟨d, ?_⟩
  let a₀ : (H (S V) 5).obj (K₀ f V) :=
    shiftedCohomologyMap 4 1 curve ((EC V ν).inv (restrictCohomology i hi 1 z))
  let a₁ : (H (S V) 5).obj (K₀ f V) :=
    ∑ j, shiftedCohomologyMap 2 3 (u j) (derivedRestriction V.inclusion' G adj 3 (e j).hom (d j))
  let b₀ : rationalSheafCohomology (openSpace (Y f V)) 5 (constantRationalSheaf (openSpace (Y f V))) :=
    (EY f V).hom a₀
  change (EY f V).hom (firstStepInclusion (K₀ f V) 5 w) = RC f V x - b₀ at hw
  change firstStepInclusion (K₀ f V) 5 w = a₁ at hd
  rw [hd] at hw
  let b₁ : rationalSheafCohomology (openSpace (Y f V)) 5 (constantRationalSheaf (openSpace (Y f V))) :=
    (EY f V).hom a₁
  change b₁ = RC f V x - b₀ at hw
  have hx' : RC f V x = b₀ + b₁ := (sub_eq_iff_eq_add.mp hw.symm).trans (add_comm _ _)
  change RC f V x = (EY f V).hom.hom (a₀ + a₁)
  rw [map_add]
  exact hx'

include hi hc hcomm hbar hbarfin in
/-- After a class has zero open Leray edge and the compact truncation has
a retraction, the curve and divisor classes account for its open restriction. -/
theorem exists_curveAndDivisorCorrections
    (curve : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    (r₀ : P₀ f ⟶ ((t B).truncLE 4).obj (P₀ f)) (hr₀ : ((t B).truncLEι 4).app (P₀ f) ≫ r₀ = 𝟙 _)
    {L : RationalSheaves (S V)} (a : F₀ f V ⟶ L) (σ : L ⟶ HF V ν)
    (hσ : σ ≫ (finiteCoverSurfaceCoefficient ν (finiteCover_isClosedMap hν hfin) hfin curve ≫ a) = 𝟙 L)
    (G : RationalSheaves B ⥤ RationalSheaves (S V)) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : G ⊣ rationalSheafPushforward V.inclusion') (ha : IsIso adj.counit)
    {I : Type} [Fintype I] (P : I → D B) (K : I → D (S V)) (e : ∀ j, G.rightDerivedFunctorPlus.obj (P j) ≅ K j)
    (m : ∀ j, L₂ V (K j) ⟶ P j) (u : ∀ j, (K j)⟦(-2 : ℤ)⟧ ⟶ K₀ f V)
    (hm : ∀ j, (singleCohomologyIso (RationalSheaves (S V)) 2).inv.app ((h (S V) 2).obj (K j)) ≫
      (h (S V) 2).map (compactDivisorLocalLayer V.inclusion' G adj ha (e j) (m j)) = 𝟙 _)
    (hAff : ∀ j, IsIso ((firstStepToDegreeOne (S V) 2).app (K j)))
    (b : ∀ j, (h (S V) 2).obj (K j) ⟶ kernel a)
    (hb : ∀ j, b j ≫ kernel.ι a = compactDivisorGysinCoefficient V.inclusion' G adj ha (e j) (m j) (u j))
    (r : kernel a ⟶ ⨁ (fun j => (h (S V) 2).obj (K j))) (hr : r ≫ biproduct.desc b = 𝟙 _)
    (hAff₄ : IsIso ((firstStepToDegreeOne (S V) 4).app (K₀ f V)))
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X)) (hx : lerayEdge (f₀ f V) 5 (RC f V x) = 0) :
    ∃ (z : Z (E := E)) (d : ∀ j, (H B 3).obj (P j)),
      let a₀ : (H (S V) 5).obj (K₀ f V) :=
        shiftedCohomologyMap 4 1 curve ((EC V ν).inv (restrictCohomology i hi 1 z))
      let a₁ : (H (S V) 5).obj (K₀ f V) :=
        ∑ j, shiftedCohomologyMap 2 3 (u j) (derivedRestriction V.inclusion' G adj 3 (e j).hom (d j))
      RC f V x = (EY f V).hom (a₀ + a₁) := by
  obtain ⟨z, w, hw, hw₀⟩ := exists_compactCurveCorrection_firstLeray f V i ν νbar hcomm hi hc
    hν hfin hbar hbarfin curve r₀ hr₀ a σ hσ x hx
  have hwp := correctedLerayClass_mem_parabolic f V i ν νbar hcomm hi hc hν hfin hbar hbarfin
    curve r₀ hr₀ x hx z w hw
  exact ⟨z, exists_curveAndDivisorCorrections_of_residual f V i ν hi hν hfin curve a σ hσ
    G adj ha P K e m u hm hAff b hb r hr hAff₄ x z w hw hw₀ hwp⟩

include hi hc hcomm hbar hbarfin in
/-- The curve and divisor classes account for the full restriction of a
class with zero compact Leray edge, under the prescribed coefficient splittings. -/
theorem exists_curveAndDivisorCorrections_of_zeroCompactEdge
    (curve : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    {L : RationalSheaves (S V)} (a : F₀ f V ⟶ L) (σ : L ⟶ HF V ν)
    (hσ : σ ≫ (finiteCoverSurfaceCoefficient ν (finiteCover_isClosedMap hν hfin) hfin curve ≫ a) = 𝟙 L)
    (G : RationalSheaves B ⥤ RationalSheaves (S V)) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : G ⊣ rationalSheafPushforward V.inclusion') (ha : IsIso adj.counit)
    {I : Type} [Fintype I] (P : I → D B) (K : I → D (S V)) (e : ∀ j, G.rightDerivedFunctorPlus.obj (P j) ≅ K j)
    (m : ∀ j, L₂ V (K j) ⟶ P j) (u : ∀ j, (K j)⟦(-2 : ℤ)⟧ ⟶ K₀ f V)
    (hm : ∀ j, (singleCohomologyIso (RationalSheaves (S V)) 2).inv.app ((h (S V) 2).obj (K j)) ≫
      (h (S V) 2).map (compactDivisorLocalLayer V.inclusion' G adj ha (e j) (m j)) = 𝟙 _)
    (hAff : ∀ j, IsIso ((firstStepToDegreeOne (S V) 2).app (K j)))
    (b : ∀ j, (h (S V) 2).obj (K j) ⟶ kernel a)
    (hb : ∀ j, b j ≫ kernel.ι a = compactDivisorGysinCoefficient V.inclusion' G adj ha (e j) (m j) (u j))
    (r : kernel a ⟶ ⨁ (fun j => (h (S V) 2).obj (K j))) (hr : r ≫ biproduct.desc b = 𝟙 _)
    (hAff₄ : IsIso ((firstStepToDegreeOne (S V) 4).app (K₀ f V)))
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X)) (hx : lerayEdge f 5 x = 0) :
    ∃ (z : Z (E := E)) (d : ∀ j, (H B 3).obj (P j)),
      let a₀ : (H (S V) 5).obj (K₀ f V) :=
        shiftedCohomologyMap 4 1 curve ((EC V ν).inv (restrictCohomology i hi 1 z))
      let a₁ : (H (S V) 5).obj (K₀ f V) :=
        ∑ j, shiftedCohomologyMap 2 3 (u j) (derivedRestriction V.inclusion' G adj 3 (e j).hom (d j))
      RC f V x = (EY f V).hom (a₀ + a₁) := by
  obtain ⟨z, w, hw, hw₀⟩ := exists_compactCurveCorrection_firstLeray_of_zeroCompactEdge f V i ν νbar
    hcomm hi hc hν hfin hbar hbarfin curve a σ hσ x hx
  have hwp := correctedLerayClass_mem_parabolic_of_zeroCompactEdge f V i ν νbar hcomm hi hc hν hfin
    hbar hbarfin curve x hx z w hw
  exact ⟨z, exists_curveAndDivisorCorrections_of_residual f V i ν hi hν hfin curve a σ hσ
    G adj ha P K e m u hm hAff b hb r hr hAff₄ x z w hw hw₀ hwp⟩

#print axioms exists_curveAndDivisorCorrections
#print axioms exists_curveAndDivisorCorrections_of_zeroCompactEdge

private abbrev stalk {S : TopCat.{0}} (x : S) :=
  TopCat.Sheaf.forget Q S ⋙ TopCat.Presheaf.stalkFunctor Q x

include hi hc hcomm hbar hbarfin in
/-- With finite boundary, compact correction by the divisors uses only
their shifted direct images and the corresponding outgoing vanishing.
The surface and divisor classes account for the same open restriction. -/
theorem exists_curveAndDivisorCorrections_of_finite_boundary [T1Space B]
    (curve : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    {L : RationalSheaves (S V)} (a : F₀ f V ⟶ L) (σ : L ⟶ HF V ν)
    (hσ : σ ≫ (finiteCoverSurfaceCoefficient ν (finiteCover_isClosedMap hν hfin) hfin curve ≫ a) = 𝟙 L)
    (G : RationalSheaves B ⥤ RationalSheaves (S V)) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : G ⊣ rationalSheafPushforward V.inclusion') (ha : IsIso adj.counit)
    (hFinite : ((V : Set B)ᶜ).Finite)
    (hStalk : ∀ y : S V, stalk (V.inclusion' y) ≅ G ⋙ stalk y)
    {I : Type} [Fintype I] (P : I → D B) (K : I → D (S V))
    (e : ∀ j, G.rightDerivedFunctorPlus.obj (P j) ≅ K j)
    (hTail : ∀ j, IsZero ((H B 6).obj (((t B).truncLT 4).obj
      (((t B).truncLT 5).obj (((t B).truncLE 4).obj (P j))))))
    (u : ∀ j, K j ⟶ K₀ f V) (b : ∀ j, (h (S V) 4).obj (K j) ⟶ kernel a)
    (hb : ∀ j, b j ≫ kernel.ι a = (h (S V) 4).map (u j))
    (r : kernel a ⟶ ⨁ (fun j => (h (S V) 4).obj (K j))) (hr : r ≫ biproduct.desc b = 𝟙 _)
    (hAff : IsIso ((firstStepToDegreeOne (S V) 4).app (K₀ f V)))
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X)) (hx : lerayEdge f 5 x = 0) :
    ∃ (z : Z (E := E)) (d : ∀ j, (H B 5).obj (P j)),
      let a₀ : (H (S V) 5).obj (K₀ f V) :=
        shiftedCohomologyMap 4 1 curve ((EC V ν).inv (restrictCohomology i hi 1 z))
      let a₁ : (H (S V) 5).obj (K₀ f V) :=
        ∑ j, (H (S V) 5).map (u j) (derivedRestriction V.inclusion' G adj 5 (e j).hom (d j))
      RC f V x = (EY f V).hom (a₀ + a₁) := by
  obtain ⟨z,w,hw,hw₀⟩ := exists_compactCurveCorrection_firstLeray_of_zeroCompactEdge f V i ν νbar
    hcomm hi hc hν hfin hbar hbarfin curve a σ hσ x hx
  have hwp := correctedLerayClass_mem_parabolic_of_zeroCompactEdge f V i ν νbar hcomm hi hc hν hfin
    hbar hbarfin curve x hx z w hw
  let F₁ := finiteCoverSurfaceCoefficient ν (finiteCover_isClosedMap hν hfin) hfin curve
  have hSection : (σ ≫ F₁) ≫ a = 𝟙 L := (Category.assoc _ _ _).trans hσ
  have hOpen (p : B) (hp : p ∉ ((V : Set B)ᶜ)) : ∃ y : S V, V.inclusion' y = p :=
    ⟨⟨p, not_not.mp hp⟩, rfl⟩
  obtain ⟨d, hd⟩ := exists_compactGysinSum_of_finite_boundary V.inclusion' G adj ha 4 a
    (σ ≫ F₁) hSection _ hFinite hOpen hStalk P K e hTail u b hb r hr hAff w hwp hw₀
  refine ⟨z,d,?_⟩
  let a₀ : (H (S V) 5).obj (K₀ f V) :=
    shiftedCohomologyMap 4 1 curve ((EC V ν).inv (restrictCohomology i hi 1 z))
  let a₁ : (H (S V) 5).obj (K₀ f V) :=
    ∑ j, (H (S V) 5).map (u j) (derivedRestriction V.inclusion' G adj 5 (e j).hom (d j))
  let b₀ : rationalSheafCohomology (openSpace (Y f V)) 5
      (constantRationalSheaf (openSpace (Y f V))) := (EY f V).hom a₀
  change (EY f V).hom (firstStepInclusion (K₀ f V) 5 w) = RC f V x - b₀ at hw
  change firstStepInclusion (K₀ f V) 5 w = a₁ at hd
  rw [hd] at hw
  let b₁ : rationalSheafCohomology (openSpace (Y f V)) 5
      (constantRationalSheaf (openSpace (Y f V))) := (EY f V).hom a₁
  change b₁ = RC f V x - b₀ at hw
  have hx' : RC f V x = b₀ + b₁ := (sub_eq_iff_eq_add.mp hw.symm).trans (add_comm _ _)
  change RC f V x = (EY f V).hom.hom (a₀ + a₁)
  rw [map_add]
  exact hx'

#print axioms exists_curveAndDivisorCorrections_of_finite_boundary

end

end MumfordUpstream.CurveSupportOpenCorrections
