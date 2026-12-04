import MumfordUpstream.CurveCoverOpenNormalization
import MumfordUpstream.CurvePureLerayLayer
import MumfordUpstream.CurveCompactCoverAffine

/-! # The finite-cover correspondence on the open Leray quotient -/

namespace MumfordUpstream.CurveFiniteSurfaceLeray

open CategoryTheory Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting
open Mumford.DerivedOpenSupport Mumford.CurveConstantExtension Mumford.FiniteDirectImage
open Mumford.SingleDegreeNormalization Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CurvePureLerayLayer MumfordUpstream.CurveCoverOpenNormalization
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.CurveCompactCoverAffine
open MumfordUpstream.CurveCompactCoverLift MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.CurveParabolicLerayShift

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev s (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (RationalSheaves S)

variable {U S : TopCat.{0}} [T2Space U] (g : U ⟶ S)
  (hg : IsClosedMap g) (hfin : ∀ x : S, (g ⁻¹' ({x} : Set S)).Finite)
  {K : D S} (u : (directImageConstant g)⟦(-4 : ℤ)⟧ ⟶ K)

private abbrev M := (rationalSheafPushforward g).obj (constantRationalSheaf U)
private abbrev a (S : TopCat.{0}) := (DerivedCategory.Plus.singleFunctors (RationalSheaves S)).shiftIso
  (-4 : ℤ) 4 0 (by decide)

/-- The same geometric action with the source represented by the actual
finite-cover coefficient sheaf in degree four. -/
def placedFiniteCoverAction : (s S 4).obj (M g) ⟶ K :=
  (a S).inv.app (M g) ≫ ((finiteCoverSingleIso g hg hfin).inv)⟦(-4 : ℤ)⟧' ≫ u

/-- The coefficient map of the operation on the degree-four direct image. -/
def finiteCoverSurfaceCoefficient : M g ⟶ (h S 4).obj K :=
  (singleCohomologyIso (RationalSheaves S) 4).inv.app (M g) ≫
    (h S 4).map (placedFiniteCoverAction g hg hfin u)

/-- The placement of the source uses the same shift as the native
degree-five cohomology operation. -/
theorem placedFiniteCoverAction_total :
    (placedCohomologyIso S 4 5 1 (by decide)).inv.app (M g) ≫
        (H S 5).map (placedFiniteCoverAction g hg hfin u) =
      (H S 1).map (finiteCoverSingleIso g hg hfin).inv ≫ shiftedCohomologyMap 4 1 u := by
  let J := (s S 0).obj (M g)
  let α := finiteCoverSingleIso g hg hfin
  let e := hypercohomologyShiftIso S (-4 : ℤ) 5 1 (by decide)
  let b := ((a S).symm.app (M g))
  let ζ := (H S 5).mapIso b
  let v := (H S 5).map u
  have hn : (H S 1).map α.inv ≫ e.inv.app (directImageConstant g) =
      e.inv.app J ≫ (H S 5).map (α.inv⟦(-4 : ℤ)⟧') := e.inv.naturality α.inv
  change (e.inv.app J ≫ ζ.inv) ≫ (H S 5).map (b.hom ≫ α.inv⟦(-4 : ℤ)⟧' ≫ u) =
      (H S 1).map α.inv ≫ e.inv.app (directImageConstant g) ≫ v
  simp only [Functor.map_comp, Category.assoc]
  change e.inv.app J ≫ ζ.inv ≫ ζ.hom ≫ (H S 5).map (α.inv⟦(-4 : ℤ)⟧') ≫ v = _
  rw [ζ.inv_hom_id_assoc, reassoc_of% hn]

/-- Every curve coefficient class has a lift to the first Leray step,
whose two evaluations are the geometric action and its coefficient class. -/
theorem exists_finiteCover_firstLeray (x : rationalSheafCohomology S 1 (M g)) :
    ∃ y : (H S 5).obj (((t S).truncLT 5).obj K),
      firstStepInclusion K 5 y =
        shiftedCohomologyMap 4 1 u ((H S 1).map (finiteCoverSingleIso g hg hfin).inv x) ∧
      (firstStepToDegreeOne S 4).app K y = sheafCohomologyMap (finiteCoverSurfaceCoefficient g hg hfin u) 1 x := by
  let J := (s S 4).obj (M g)
  let i := ((t S).truncLTι 5).app J
  let : IsIso i := ((t S).isLE_iff_isIso_truncLTι_app 4 5 (by decide) J).mp inferInstance
  let I := (H S 5).mapIso (asIso i)
  let p := (placedCohomologyIso S 4 5 1 (by decide)).app (M g)
  let u₄ := placedFiniteCoverAction g hg hfin u
  let b := (H S 5).map (((t S).truncLT 5).map u₄)
  let z := I.inv (p.inv x)
  have hz : I.hom z = p.inv x := ConcreteCategory.congr_hom I.inv_hom_id (p.inv x)
  have hp : p.hom (I.hom z) = x := by rw [hz]; exact ConcreteCategory.congr_hom p.inv_hom_id x
  refine ⟨b z, ?_, ?_⟩
  · have hn := congrArg (H S 5).map (((t S).truncLTι 5).naturality u₄)
    simp only [Functor.map_comp] at hn
    have h₀ : firstStepInclusion K 5 (b z) = (H S 5).map u₄ (I.hom z) := ConcreteCategory.congr_hom hn z
    rw [h₀, hz]
    exact ConcreteCategory.congr_hom (placedFiniteCoverAction_total g hg hfin u) x
  · have hw := ConcreteCategory.congr_hom (placedMap_firstLeray 4 (M g) K u₄) z
    change (firstStepToDegreeOne S 4).app K (b z) =
      sheafCohomologyMap (finiteCoverSurfaceCoefficient g hg hfin u) 1 (p.hom (I.hom z)) at hw
    rw [hp] at hw
    exact hw

#print axioms placedFiniteCoverAction_total
#print axioms exists_finiteCover_firstLeray

section Compact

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
private abbrev fi := finiteCover_isClosedMap hν hνfin

/-- The compact-cover coefficient class has the same native restriction
as the original compact curve through the finite direct image. -/
theorem compactCoverClass_as_native_restriction (z : Z (E := E)) :
    (H (opTop V) 1).map (finiteCoverSingleIso ν (fi V ν hν hνfin) hνfin).inv
      (compactCoverClass V i ν νbar hcomm hi hν hνfin hbar hbarfin z) =
    (hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)).inv (restrictCohomology i hi 1 z) := by
  let p := coverOpenCohomologyIso i V.inclusion' ν νbar hcomm (fi V ν hν hνfin) hνfin hbar hbarfin
  let q := hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)
  let α := (H (opTop V) 1).map (finiteCoverSingleIso ν (fi V ν hν hνfin) hνfin).inv
  let x := restrictCohomology i hi 1 z
  have hq := coverOpenCohomologyIso_normalized i V.inclusion' ν νbar hcomm (fi V ν hν hνfin) hνfin hbar hbarfin
  change p.hom = α ≫ q.hom at hq
  have h₀ : p.inv ≫ α = q.inv := by
    apply (cancel_mono q.hom).mp
    rw [Category.assoc, ← hq, p.inv_hom_id, q.inv_hom_id]
    rfl
  exact ConcreteCategory.congr_hom h₀ x

include νbar hcomm hi hbar hbarfin in
private theorem exists_compactCurveCorrection_of_coverLift
    (u : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    {L : RationalSheaves (opTop V)} (a : (h (opTop V) 4).obj (K₀ f V) ⟶ L)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (y : (H (opTop V) 5).obj (((t (opTop V)).truncLE 4).obj (K₀ f V))) (z : Z (E := E))
    (hy : lerayStepOne (f₀ f V) 5 y = restrictCohomology (X₀ f V).inclusion' (X₀ f V).isOpenEmbedding 5 x)
    (hz : sheafCohomologyMap (finiteCoverSurfaceCoefficient ν (fi V ν hν hνfin) hνfin u ≫ a) 1
        (compactCoverClass V i ν νbar hcomm hi hν hνfin hbar hbarfin z) =
      sheafCohomologyMap a 1
        ((parabolicLayerCohomologyShiftIso V.inclusion' 4 (directImageSheafFour (f₀ f V))).hom
          ((H (opTop V) 5).map (openLerayLayerFour f V) y))) :
    ∃ w : (H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K₀ f V)),
      let corr : rationalSheafCohomology (opTop (X₀ f V)) 5 (constantRationalSheaf (opTop (X₀ f V))) :=
        (hypercohomology_pushforwardIso (f₀ f V) 5 (constantRationalComplex (opTop (X₀ f V)))).hom
          (shiftedCohomologyMap 4 1 u ((hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)).inv
            (restrictCohomology i hi 1 z)))
      lerayStepOne (f₀ f V) 5 w = restrictCohomology (X₀ f V).inclusion' (X₀ f V).isOpenEmbedding 5 x - corr ∧
      sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K₀ f V) w) = 0 := by
  let b := finiteCoverSurfaceCoefficient ν (fi V ν hν hνfin) hνfin u
  let c := compactCoverClass V i ν νbar hcomm hi hν hνfin hbar hbarfin
  change ((H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K₀ f V)) : Type) at y
  obtain ⟨y', hy', hz'⟩ := exists_finiteCover_firstLeray ν (fi V ν hν hνfin) hνfin u (c z)
  have hn := compactCoverClass_as_native_restriction V i ν νbar hcomm hi hν hνfin hbar hbarfin z
  rw [hn] at hy'
  have hq := ConcreteCategory.congr_hom (coverLiftDegreeOne_eq_firstStep f V) y
  refine ⟨y - y', ?_, ?_⟩
  · change (lerayStepOne (f₀ f V) 5).hom (y - y') = _
    rw [map_sub, hy]
    let e := hypercohomology_pushforwardIso (f₀ f V) 5 (constantRationalComplex (opTop (X₀ f V)))
    change _ - e.hom (firstStepInclusion (K₀ f V) 5 y') = _
    rw [hy']
  · let m := firstStepToDegreeOne (opTop V) 4
    let F := s (opTop V) 0 ⋙ H (opTop V) 1
    change (F.map a).hom ((m.app (K₀ f V)).hom (y - y')) = 0
    rw [map_sub, map_sub]
    change F.map a (m.app (K₀ f V) y) - F.map a (m.app (K₀ f V) y') = 0
    change F.map (b ≫ a) (c z) =
      F.map a ((parabolicLayerCohomologyShiftIso V.inclusion' 4 ((h (opTop V) 4).obj (K₀ f V))).hom
        ((H (opTop V) 5).map (openLerayLayerFour f V) y)) at hz
    change (parabolicLayerCohomologyShiftIso V.inclusion' 4 ((h (opTop V) 4).obj (K₀ f V))).hom
      ((H (opTop V) 5).map (openLerayLayerFour f V) y) = m.app (K₀ f V) y at hq
    rw [hq, F.map_comp] at hz
    change F.map a (F.map b (c z)) = F.map a (m.app (K₀ f V) y) at hz
    rw [hz', ← hz]
    change F.map a (F.map b (c z)) - F.map a (F.map b (c z)) = 0
    exact sub_self _

include hc νbar hcomm hi hbar hbarfin in
/-- The native action of a compact curve class kills the prescribed
quotient of the open first Leray term. Its coefficient operation is
the cohomology sheaf of the same shifted morphism. -/
theorem exists_compactCurveCorrection_firstLeray
    (u : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    (r : directImageConstant f ⟶ ((t B).truncLE 4).obj (directImageConstant f))
    (hr : ((t B).truncLEι 4).app (directImageConstant f) ≫ r = 𝟙 _)
    {L : RationalSheaves (opTop V)} (a : (h (opTop V) 4).obj (K₀ f V) ⟶ L)
    (σ : L ⟶ M ν) (hs : σ ≫ (finiteCoverSurfaceCoefficient ν (fi V ν hν hνfin) hνfin u ≫ a) = 𝟙 L)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (hx : lerayEdge (f₀ f V) 5 (restrictCohomology (X₀ f V).inclusion' (X₀ f V).isOpenEmbedding 5 x) = 0) :
    ∃ (z : Z (E := E)) (w : (H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K₀ f V))),
      let corr : rationalSheafCohomology (opTop (X₀ f V)) 5 (constantRationalSheaf (opTop (X₀ f V))) :=
        (hypercohomology_pushforwardIso (f₀ f V) 5 (constantRationalComplex (opTop (X₀ f V)))).hom
          (shiftedCohomologyMap 4 1 u ((hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)).inv
            (restrictCohomology i hi 1 z)))
      lerayStepOne (f₀ f V) 5 w = restrictCohomology (X₀ f V).inclusion' (X₀ f V).isOpenEmbedding 5 x - corr ∧
      sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K₀ f V) w) = 0 := by
  let b := finiteCoverSurfaceCoefficient ν (fi V ν hν hνfin) hνfin u
  obtain ⟨y, z, hy, hz⟩ := compactLerayQuotient_lifts_to_compactCover f V i ν νbar hcomm hi hc hν hνfin hbar hbarfin
    r hr a (b ≫ a) σ hs x hx
  exact ⟨z, exists_compactCurveCorrection_of_coverLift f V i ν νbar hcomm hi hν hνfin hbar hbarfin
    u a x y z hy hz⟩

include hc νbar hcomm hi hbar hbarfin in
/-- A zero compact Leray edge suffices for the same curve correction
when the open coefficient morphism admits a section. -/
theorem exists_compactCurveCorrection_firstLeray_of_zeroCompactEdge
    (u : (directImageConstant ν)⟦(-4 : ℤ)⟧ ⟶ K₀ f V)
    {L : RationalSheaves (opTop V)} (a : (h (opTop V) 4).obj (K₀ f V) ⟶ L)
    (σ : L ⟶ M ν) (hs : σ ≫ (finiteCoverSurfaceCoefficient ν (fi V ν hν hνfin) hνfin u ≫ a) = 𝟙 L)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X)) (hx : lerayEdge f 5 x = 0) :
    ∃ (z : Z (E := E)) (w : (H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K₀ f V))),
      let corr : rationalSheafCohomology (opTop (X₀ f V)) 5 (constantRationalSheaf (opTop (X₀ f V))) :=
        (hypercohomology_pushforwardIso (f₀ f V) 5 (constantRationalComplex (opTop (X₀ f V)))).hom
          (shiftedCohomologyMap 4 1 u ((hypercohomology_pushforwardIso ν 1 (constantRationalComplex C)).inv
            (restrictCohomology i hi 1 z)))
      lerayStepOne (f₀ f V) 5 w = restrictCohomology (X₀ f V).inclusion' (X₀ f V).isOpenEmbedding 5 x - corr ∧
      sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K₀ f V) w) = 0 := by
  let b := finiteCoverSurfaceCoefficient ν (fi V ν hν hνfin) hνfin u
  obtain ⟨y, z, hy, hz⟩ := compactLerayQuotient_lifts_to_compactCover_of_zeroCompactEdge
    f V i ν νbar hcomm hi hc hν hνfin hbar hbarfin a (b ≫ a) σ hs x hx
  exact ⟨z, exists_compactCurveCorrection_of_coverLift f V i ν νbar hcomm hi hν hνfin hbar hbarfin
    u a x y z hy hz⟩

#print axioms compactCoverClass_as_native_restriction
#print axioms exists_compactCurveCorrection_firstLeray
#print axioms exists_compactCurveCorrection_firstLeray_of_zeroCompactEdge

end Compact

end

end MumfordUpstream.CurveFiniteSurfaceLeray
