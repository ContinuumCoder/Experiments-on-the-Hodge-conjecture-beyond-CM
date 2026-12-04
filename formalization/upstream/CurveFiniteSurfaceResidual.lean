import MumfordUpstream.CurveFiniteSurfaceLeray

/-! # The residual class after the compact curve correction -/

namespace MumfordUpstream.CurveFiniteSurfaceResidual

open CategoryTheory Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting
open Mumford.DerivedOpenSupport Mumford.CurveConstantExtension Mumford.FiniteDirectImage
open Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CurveCoverOpenNormalization MumfordUpstream.CurveCoverCompactImage
open MumfordUpstream.CurveCompactCoverLift MumfordUpstream.CurveCompactCoverAffine
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.CurveParabolicLerayShift
open MumfordUpstream.RationalDirectImageOpenBaseChange MumfordUpstream.RationalOpenBaseChangeMate

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev opTop {B : TopCat.{0}} (V : Opens B) := (Opens.toTopCat B).obj V

variable {X B C E : TopCat.{0}} [T2Space C] [T2Space E] (f : X ⟶ B) (V : Opens B)
  (i : C ⟶ E) (ν : C ⟶ opTop V) (νbar : E ⟶ B) (hcomm : i ≫ νbar = ν ≫ V.inclusion')
  (hi : Topology.IsOpenEmbedding i) (hc : HasConnectedPreimageBasis i)
  (hν : IsCoveringMap ν) (hνfin : ∀ y : opTop V, (ν ⁻¹' ({y} : Set (opTop V))).Finite)
  (hbar : IsClosedMap νbar) (hbarfin : ∀ y : B, (νbar ⁻¹' ({y} : Set B)).Finite)

private abbrev X₀ := (Opens.map f).obj V
private abbrev f₀ := restrictedMap f V
private abbrev K₀ := directImageConstant (f₀ f V)
private abbrev Z := rationalSheafCohomology E 1 (constantRationalSheaf E)
private abbrev M := (rationalSheafPushforward ν).obj (constantRationalSheaf C)
private abbrev E₀ := hypercohomology_pushforwardIso (f₀ f V) 5 (constantRationalComplex (opTop (X₀ f V)))
private abbrev R₀ := restrictCohomology (X₀ f V).inclusion' (X₀ f V).isOpenEmbedding 5
private abbrev Layer := (H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K₀ f V))
private abbrev DegOne := (firstStepToDegreeOne (opTop V) 4).app (K₀ f V)

include hc in
/-- The restriction of every compact covering-curve class belongs to
the parabolic subspace of the actual finite-cover coefficients. -/
theorem compactCoverClass_mem_parabolic (z : Z (E := E)) :
    compactCoverClass V i ν νbar hcomm hi hν hνfin hbar hbarfin z ∈ parabolicImage V.inclusion' (M V ν) := by
  let fi := finiteCover_isClosedMap hν hνfin
  let c := coverCompactCohomologyIso i V.inclusion' ν νbar hcomm fi hνfin hbar hbarfin hi hc
  let e := coverOpenCohomologyIso i V.inclusion' ν νbar hcomm fi hνfin hbar hbarfin
  let p := parabolicInclusion V.inclusion' (M V ν)
  refine ⟨c.hom z, ?_⟩
  have h := ConcreteCategory.congr_hom
    (coverCompactCohomologyIso_inclusion i V.inclusion' ν νbar hcomm fi hνfin hbar hbarfin hi hc) z
  change e.hom (p (c.hom z)) = restrictCohomology i hi 1 z at h
  change p (c.hom z) = e.inv (restrictCohomology i hi 1 z)
  rw [← h]
  exact (ConcreteCategory.congr_hom e.hom_inv_id (p (c.hom z))).symm

include hc νbar hcomm hν hνfin hbar hbarfin in
private theorem correctedLerayClass_mem_parabolic_of_lift
    (u : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (y : Layer f V)
    (hy : compactToOpenLerayRestriction f V 5
      ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).inv x) =
        (H (opTop V) 5).map (((t (opTop V)).truncLEι 4).app (K₀ f V)) y)
    (hp : (parabolicLayerCohomologyShiftIso V.inclusion' 4 ((h (opTop V) 4).obj (K₀ f V))).hom
      ((H (opTop V) 5).map (openLerayLayerFour f V) y) ∈
        parabolicImage V.inclusion' ((h (opTop V) 4).obj (K₀ f V)))
    (z : Z (E := E)) (w : Layer f V)
    (hw : let corr : rationalSheafCohomology (opTop (X₀ f V)) 5 (constantRationalSheaf (opTop (X₀ f V))) :=
        (E₀ f V).hom (shiftedCohomologyMap 4 1 u
          ((hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)).inv (restrictCohomology i hi 1 z)))
      lerayStepOne (f₀ f V) 5 w = R₀ f V x - corr) :
    DegOne f V w ∈ parabolicImage V.inclusion' ((h (opTop V) 4).obj (K₀ f V)) := by
  let e := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
  let x₀ := e.inv x
  have hxe : e.hom x₀ = x := ConcreteCategory.congr_hom e.inv_hom_id x
  have hres := ConcreteCategory.congr_hom (compactToOpenLerayRestriction_eq_totalRestriction f V 5) x₀
  change (E₀ f V).hom (compactToOpenLerayRestriction f V 5 x₀) = R₀ f V (e.hom x₀) at hres
  rw [hxe] at hres
  have hy₀ : lerayStepOne (f₀ f V) 5 y = R₀ f V x := by
    change (E₀ f V).hom ((H (opTop V) 5).map (((t (opTop V)).truncLEι 4).app (K₀ f V)) y) = _
    rw [← hy]
    exact hres
  let fi := finiteCover_isClosedMap hν hνfin
  let b := finiteCoverSurfaceCoefficient ν fi hνfin u
  let c := compactCoverClass V i ν νbar hcomm hi hν hνfin hbar hbarfin
  obtain ⟨y', hy', hz'⟩ := exists_finiteCover_firstLeray ν fi hνfin u (c z)
  have hp' : c z ∈ parabolicImage V.inclusion' (M V ν) :=
    compactCoverClass_mem_parabolic V i ν νbar hcomm hi hc hν hνfin hbar hbarfin z
  have hq := ConcreteCategory.congr_hom (coverLiftDegreeOne_eq_firstStep f V) y
  change (parabolicLayerCohomologyShiftIso V.inclusion' 4 ((h (opTop V) 4).obj (K₀ f V))).hom
      ((H (opTop V) 5).map (openLerayLayerFour f V) y) = DegOne f V y at hq
  have hq₀ : DegOne f V y ∈ parabolicImage V.inclusion' ((h (opTop V) 4).obj (K₀ f V)) := hq ▸ hp
  have hq' : DegOne f V y' ∈ parabolicImage V.inclusion' ((h (opTop V) 4).obj (K₀ f V)) := by
    rw [show DegOne f V y' = sheafCohomologyMap b 1 (c z) from hz']
    obtain ⟨q, hq⟩ := hp'
    refine ⟨parabolicCohomologyMap V.inclusion' b q, ?_⟩
    have hn := ConcreteCategory.congr_hom (parabolicInclusion_naturality V.inclusion' b) q
    change parabolicInclusion V.inclusion' ((h (opTop V) 4).obj (K₀ f V))
      (parabolicCohomologyMap V.inclusion' b q) =
      sheafCohomologyMap b 1 (parabolicInclusion V.inclusion' (M V ν) q) at hn
    rw [show parabolicInclusion V.inclusion' (M V ν) q = c z from hq] at hn
    exact hn
  have hn := compactCoverClass_as_native_restriction V i ν νbar hcomm hi hν hνfin hbar hbarfin z
  rw [hn] at hy'
  have hyc := congrArg (fun x => (E₀ f V).hom x) hy'
  let corr : rationalSheafCohomology (opTop (X₀ f V)) 5 (constantRationalSheaf (opTop (X₀ f V))) :=
    (E₀ f V).hom (shiftedCohomologyMap 4 1 u
      ((hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)).inv (restrictCohomology i hi 1 z)))
  change lerayStepOne (f₀ f V) 5 y' = corr at hyc
  have hd : w = y - y' := by
    apply lerayStepOne_injective (f₀ f V) 5
    dsimp only at hw
    change lerayStepOne (f₀ f V) 5 w = (lerayStepOne (f₀ f V) 5).hom (y - y')
    rw [hw, map_sub, hy₀, hyc]
  rw [hd]
  change (DegOne f V).hom (y - y') ∈ _
  rw [map_sub]
  exact (parabolicImage V.inclusion' ((h (opTop V) 4).obj (K₀ f V))).sub_mem hq₀ hq'

include hc νbar hcomm hν hνfin hbar hbarfin in
/-- After the compact curve correction, the exact remaining Leray
class is still parabolic in the genuine degree-four local system. -/
theorem correctedLerayClass_mem_parabolic
    (u : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    (r : directImageConstant f ⟶ ((t B).truncLE 4).obj (directImageConstant f))
    (hr : ((t B).truncLEι 4).app (directImageConstant f) ≫ r = 𝟙 _)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (hx : lerayEdge (f₀ f V) 5 (R₀ f V x) = 0) (z : Z (E := E)) (w : Layer f V)
    (hw : let corr : rationalSheafCohomology (opTop (X₀ f V)) 5 (constantRationalSheaf (opTop (X₀ f V))) :=
        (E₀ f V).hom (shiftedCohomologyMap 4 1 u
          ((hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)).inv (restrictCohomology i hi 1 z)))
      lerayStepOne (f₀ f V) 5 w = R₀ f V x - corr) :
    DegOne f V w ∈ parabolicImage V.inclusion' ((h (opTop V) 4).obj (K₀ f V)) := by
  let e := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
  let x₀ := e.inv x
  have hxe : e.hom x₀ = x := ConcreteCategory.congr_hom e.inv_hom_id x
  have hres := ConcreteCategory.congr_hom (compactToOpenLerayRestriction_eq_totalRestriction f V 5) x₀
  change (E₀ f V).hom (compactToOpenLerayRestriction f V 5 x₀) = R₀ f V (e.hom x₀) at hres
  rw [hxe] at hres
  have hκ : lerayEdge (f₀ f V) 5 ((E₀ f V).hom (compactToOpenLerayRestriction f V 5 x₀)) = 0 := by
    rw [hres]
    exact hx
  obtain ⟨y, hy, hp⟩ := compactKernel_mem_parabolicH1 f V r hr x₀ hκ
  exact correctedLerayClass_mem_parabolic_of_lift f V i ν νbar hcomm hi hc hν hνfin hbar hbarfin
    u x y hy hp z w hw

include hc νbar hcomm hν hνfin hbar hbarfin in
/-- The residual term is parabolic when the original compact edge vanishes. -/
theorem correctedLerayClass_mem_parabolic_of_zeroCompactEdge
    (u : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (hx : lerayEdge f 5 x = 0) (z : Z (E := E)) (w : Layer f V)
    (hw : let corr : rationalSheafCohomology (opTop (X₀ f V)) 5 (constantRationalSheaf (opTop (X₀ f V))) :=
        (E₀ f V).hom (shiftedCohomologyMap 4 1 u
          ((hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)).inv (restrictCohomology i hi 1 z)))
      lerayStepOne (f₀ f V) 5 w = R₀ f V x - corr) :
    DegOne f V w ∈ parabolicImage V.inclusion' ((h (opTop V) 4).obj (K₀ f V)) := by
  let e := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
  let x₀ := e.inv x
  have hxe : e.hom x₀ = x := ConcreteCategory.congr_hom e.inv_hom_id x
  have hκ : lerayEdge f 5 (e.hom x₀) = 0 := by rwa [hxe]
  obtain ⟨y, hy, hp⟩ := compactKernel_mem_parabolicH1_of_zeroCompactEdge f V x₀ hκ
  exact correctedLerayClass_mem_parabolic_of_lift f V i ν νbar hcomm hi hc hν hνfin hbar hbarfin
    u x y hy hp z w hw

#print axioms compactCoverClass_mem_parabolic
#print axioms correctedLerayClass_mem_parabolic
#print axioms correctedLerayClass_mem_parabolic_of_zeroCompactEdge

end

end MumfordUpstream.CurveFiniteSurfaceResidual
