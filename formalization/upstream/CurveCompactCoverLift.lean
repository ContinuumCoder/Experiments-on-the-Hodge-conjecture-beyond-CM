import MumfordUpstream.RationalOpenBaseChangeMate
import MumfordUpstream.CurveParabolicLerayShift
import MumfordUpstream.CurveCoverEquivariantCoefficients

/-! # Compact lifts through the actual finite covering curve -/

namespace MumfordUpstream.CurveCompactCoverLift

open CategoryTheory Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open Mumford.CurveConstantExtension Mumford.FiniteDirectImage Mumford.CurveSheafLifting
open MumfordUpstream.RationalDirectImageOpenBaseChange MumfordUpstream.RationalOpenBaseChangeMate
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.CurveParabolicLerayShift
open MumfordUpstream.CurveCoverEquivariantCoefficients

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev H (X : TopCat.{0}) (n : ℤ) := rationalHypercohomology X n
private abbrev opTop {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

variable {X B : TopCat.{0}} (f : X ⟶ B) (V : Opens B)

private abbrev U := (Opens.map f).obj V
private abbrev g := restrictedMap f V
private abbrev low := ((t (opTop V)).truncLE 4).obj (directImageConstant (g f V))

variable {A E : TopCat.{0}} [T2Space A] [T2Space E] (i : A ⟶ E) (ν : A ⟶ opTop V)
    (νbar : E ⟶ B) (hcomm : i ≫ νbar = ν ≫ V.inclusion')
    (hi : Topology.IsOpenEmbedding i) (hconn : HasConnectedPreimageBasis i)
    (hν : IsCoveringMap ν) (hfin : ∀ s : opTop V, (ν ⁻¹' ({s} : Set (opTop V))).Finite)
    (hνbar : IsClosedMap νbar) (hfinbar : ∀ s : B, (νbar ⁻¹' ({s} : Set B)).Finite)

private abbrev M := (rationalSheafPushforward ν).obj (constantRationalSheaf A)

/-- Restrict a class on the compact covering curve and identify it with
cohomology of the actual finite-cover direct image on the base. -/
def compactCoverClass : rationalSheafCohomology E 1 (constantRationalSheaf E) ⟶
    rationalSheafCohomology (opTop V) 1 (M V ν) :=
  restrictCohomology i hi 1 ≫
    (coverOpenCohomologyIso i V.inclusion' ν νbar hcomm (finiteCover_isClosedMap hν hfin) hfin hνbar hfinbar).inv

include hconn in
private theorem compactLerayQuotient_lifts_to_compactCover_of_parabolicH1
    {L : RationalSheaves (opTop V)} (a : directImageSheafFour (g f V) ⟶ L)
    (b : M V ν ⟶ L) (s : L ⟶ M V ν) (hs : s ≫ b = 𝟙 L)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (y : (H (opTop V) 5).obj (low f V))
    (hy : compactToOpenLerayRestriction f V 5
      ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).inv x) =
        (H (opTop V) 5).map (((t (opTop V)).truncLEι 4).app (directImageConstant (g f V))) y)
    (hp : (parabolicLayerCohomologyShiftIso V.inclusion' 4 (directImageSheafFour (g f V))).hom
      ((H (opTop V) 5).map (openLerayLayerFour f V) y) ∈
        parabolicImage V.inclusion' (directImageSheafFour (g f V))) :
    ∃ z : rationalSheafCohomology E 1 (constantRationalSheaf E),
      lerayStepOne (g f V) 5 y = restrictCohomology (U f V).inclusion' (U f V).isOpenEmbedding 5 x ∧
      sheafCohomologyMap b 1 (compactCoverClass V i ν νbar hcomm hi hν hfin hνbar hfinbar z) =
        sheafCohomologyMap a 1
          ((parabolicLayerCohomologyShiftIso V.inclusion' 4 (directImageSheafFour (g f V))).hom
            ((H (opTop V) 5).map (openLerayLayerFour f V) y)) := by
  let d := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
  let x₀ := d.inv x
  let c := hypercohomology_pushforwardIso (g f V) 5 (constantRationalComplex (opTop (U f V)))
  let res := restrictCohomology (U f V).inclusion' (U f V).isOpenEmbedding 5
  have xd : d.hom x₀ = x := ConcreteCategory.congr_hom d.inv_hom_id x
  have hq := ConcreteCategory.congr_hom (compactToOpenLerayRestriction_eq_totalRestriction f V 5) x₀
  change c.hom (compactToOpenLerayRestriction f V 5 x₀) = res (d.hom x₀) at hq
  rw [xd] at hq
  let F := directImageSheafFour (g f V)
  let z₀ := (parabolicLayerCohomologyShiftIso V.inclusion' 4 F).hom
    ((H (opTop V) 5).map (openLerayLayerFour f V) y)
  have hp₀ : z₀ ∈ parabolicImage V.inclusion' F := hp
  have hT : sheafCohomologyMap a 1 z₀ ∈ parabolicImage V.inclusion' L := by
    obtain ⟨w, hw⟩ := hp₀
    refine ⟨parabolicCohomologyMap V.inclusion' a w, ?_⟩
    have h := ConcreteCategory.congr_hom (parabolicInclusion_naturality V.inclusion' a) w
    change parabolicInclusion V.inclusion' L (parabolicCohomologyMap V.inclusion' a w) =
      sheafCohomologyMap a 1 (parabolicInclusion V.inclusion' F w) at h
    rw [show parabolicInclusion V.inclusion' F w = z₀ from hw] at h
    exact h
  have hS := parabolicImage_map_eq_of_rightInverse V.inclusion' b s hs
  have hY : sheafCohomologyMap a 1 z₀ ∈
      (parabolicImage V.inclusion' (M V ν)).map (sheafCohomologyMap b 1).hom := hS.symm ▸ hT
  obtain ⟨z₁, ⟨t₁, ht₁⟩, hz₁⟩ := hY
  let e₀ := coverCompactCohomologyIso i V.inclusion' ν νbar hcomm
    (finiteCover_isClosedMap hν hfin) hfin hνbar hfinbar hi hconn
  let e₁ := coverOpenCohomologyIso i V.inclusion' ν νbar hcomm
    (finiteCover_isClosedMap hν hfin) hfin hνbar hfinbar
  let z := e₀.inv t₁
  refine ⟨z, ?_, ?_⟩
  · change c.hom ((H (opTop V) 5).map (((t (opTop V)).truncLEι 4).app (directImageConstant (g f V))) y) = res x
    rw [← hy]
    exact hq
  · have hc := coverCompactCohomologyIso_inclusion i V.inclusion' ν νbar hcomm
      (finiteCover_isClosedMap hν hfin) hfin hνbar hfinbar hi hconn
    have hz : e₀.hom z = t₁ := ConcreteCategory.congr_hom e₀.inv_hom_id t₁
    have hw := ConcreteCategory.congr_hom hc z
    change e₁.hom (parabolicInclusion V.inclusion' (M V ν) (e₀.hom z)) = restrictCohomology i hi 1 z at hw
    rw [hz, show parabolicInclusion V.inclusion' (M V ν) t₁ = z₁ from ht₁] at hw
    have hzi : compactCoverClass V i ν νbar hcomm hi hν hfin hνbar hfinbar z = z₁ := by
      change e₁.inv (restrictCohomology i hi 1 z) = z₁
      rw [← hw]
      exact ConcreteCategory.congr_hom e₁.hom_inv_id z₁
    rw [hzi]
    exact hz₁

include hconn in
/-- A compact degree-five class with zero native open Leray edge lifts
in the quotient of its degree-four Leray term to a class on the compact
covering curve. The geometric decomposition supplies one compact retraction;
the coefficient surjection is required to split on the open. -/
theorem compactLerayQuotient_lifts_to_compactCover
    (r : directImageConstant f ⟶ ((t B).truncLE 4).obj (directImageConstant f))
    (hr : ((t B).truncLEι 4).app (directImageConstant f) ≫ r = 𝟙 _)
    {L : RationalSheaves (opTop V)} (a : directImageSheafFour (g f V) ⟶ L)
    (b : M V ν ⟶ L) (s : L ⟶ M V ν) (hs : s ≫ b = 𝟙 L)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (hx : lerayEdge (g f V) 5 (restrictCohomology (U f V).inclusion' (U f V).isOpenEmbedding 5 x) = 0) :
    ∃ (y : (H (opTop V) 5).obj (low f V)) (z : rationalSheafCohomology E 1 (constantRationalSheaf E)),
      lerayStepOne (g f V) 5 y = restrictCohomology (U f V).inclusion' (U f V).isOpenEmbedding 5 x ∧
      sheafCohomologyMap b 1 (compactCoverClass V i ν νbar hcomm hi hν hfin hνbar hfinbar z) =
        sheafCohomologyMap a 1
          ((parabolicLayerCohomologyShiftIso V.inclusion' 4 (directImageSheafFour (g f V))).hom
            ((H (opTop V) 5).map (openLerayLayerFour f V) y)) := by
  let d := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
  let x₀ := d.inv x
  let c := hypercohomology_pushforwardIso (g f V) 5 (constantRationalComplex (opTop (U f V)))
  let res := restrictCohomology (U f V).inclusion' (U f V).isOpenEmbedding 5
  have xd : d.hom x₀ = x := ConcreteCategory.congr_hom d.inv_hom_id x
  have hq := ConcreteCategory.congr_hom (compactToOpenLerayRestriction_eq_totalRestriction f V 5) x₀
  change c.hom (compactToOpenLerayRestriction f V 5 x₀) = res (d.hom x₀) at hq
  rw [xd] at hq
  have hκ : lerayEdge (g f V) 5 (c.hom (compactToOpenLerayRestriction f V 5 x₀)) = 0 := by
    rw [hq]
    exact hx
  obtain ⟨y, hy, hp⟩ := compactKernel_mem_parabolicH1 f V r hr x₀ hκ
  exact ⟨y, compactLerayQuotient_lifts_to_compactCover_of_parabolicH1
    f V i ν νbar hcomm hi hconn hν hfin hνbar hfinbar a b s hs x y hy hp⟩

include hconn in
/-- A compact degree-five class with zero compact Leray edge admits the
same covering-curve lift when the open coefficient surjection splits. -/
theorem compactLerayQuotient_lifts_to_compactCover_of_zeroCompactEdge
    {L : RationalSheaves (opTop V)} (a : directImageSheafFour (g f V) ⟶ L)
    (b : M V ν ⟶ L) (s : L ⟶ M V ν) (hs : s ≫ b = 𝟙 L)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (hx : lerayEdge f 5 x = 0) :
    ∃ (y : (H (opTop V) 5).obj (low f V)) (z : rationalSheafCohomology E 1 (constantRationalSheaf E)),
      lerayStepOne (g f V) 5 y = restrictCohomology (U f V).inclusion' (U f V).isOpenEmbedding 5 x ∧
      sheafCohomologyMap b 1 (compactCoverClass V i ν νbar hcomm hi hν hfin hνbar hfinbar z) =
        sheafCohomologyMap a 1
          ((parabolicLayerCohomologyShiftIso V.inclusion' 4 (directImageSheafFour (g f V))).hom
            ((H (opTop V) 5).map (openLerayLayerFour f V) y)) := by
  let d := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
  let x₀ := d.inv x
  have xd : d.hom x₀ = x := ConcreteCategory.congr_hom d.inv_hom_id x
  have hκ : lerayEdge f 5 (d.hom x₀) = 0 := by rwa [xd]
  obtain ⟨y, hy, hp⟩ := compactKernel_mem_parabolicH1_of_zeroCompactEdge f V x₀ hκ
  exact ⟨y, compactLerayQuotient_lifts_to_compactCover_of_parabolicH1
    f V i ν νbar hcomm hi hconn hν hfin hνbar hfinbar a b s hs x y hy hp⟩

#print axioms compactLerayQuotient_lifts_to_compactCover
#print axioms compactLerayQuotient_lifts_to_compactCover_of_zeroCompactEdge

/-- A finite-transition presentation of the actual coefficient map supplies
the splitting by averaging on the common covering space. -/
theorem finiteCoverMorphism_split_of_presentation {S T : TopCat.{0}} (p : T ⟶ S)
    {G : Type} [Group G] [Fintype G] (deck : G → T ≃ₜ T)
    (hdeck : ∀ (g : G) (t : T), p (deck g t) = p t)
    {M₀ L₀ : Coeff} (ρ : G →* M₀ ≃ₗ[ℚ] M₀) (σ : G →* L₀ ≃ₗ[ℚ] L₀)
    (a : M₀ →ₗ[ℚ] L₀) (ha : ∀ (g : G) (m : M₀), a (ρ g m) = σ g (a m)) (hs : Function.Surjective a)
    {F L : RationalSheaves S} (b : F ⟶ L)
    (eF : F ≅ descendedCoefficients p deck hdeck M₀ ρ)
    (eL : L ≅ descendedCoefficients p deck hdeck L₀ σ)
    (h : b ≫ eL.hom = eF.hom ≫ descendedCoefficientMap p deck hdeck ρ σ a ha) :
    ∃ s : L ⟶ F, s ≫ b = 𝟙 L := by
  obtain ⟨s, hS⟩ := exists_descendedCoefficientMap_section ρ σ p deck hdeck a ha hs
  refine ⟨eL.hom ≫ s ≫ eF.inv, ?_⟩
  apply (cancel_mono eL.hom).mp
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Category.id_comp]
  let d := descendedCoefficientMap p deck hdeck ρ σ a ha
  change (eL.hom ≫ s) ≫ d = eL.hom
  calc
    _ = eL.hom ≫ (s ≫ d) := Category.assoc eL.hom s d
    _ = _ := (congrArg (eL.hom ≫ ·) hS).trans (Category.comp_id eL.hom)

#print axioms finiteCoverMorphism_split_of_presentation

end

end MumfordUpstream.CurveCompactCoverLift
