import MumfordUpstream.CurveFiniteSurfaceResidual

/-! Jointly surjective families of surface coefficients lift through the
actual compact covering curves, with the finite sum normalized in
parabolic cohomology. -/

namespace MumfordUpstream.CurveFiniteSurfaceLeray

open CategoryTheory Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.CurveConstantExtension
open Mumford.CurveSheafLifting Mumford.DerivedOpenSupport Mumford.FiniteDirectImage
open MumfordUpstream.CurveCoverOpenNormalization MumfordUpstream.CurveCoverCompactImage
open MumfordUpstream.CurveCompactCoverLift MumfordUpstream.CurveFiniteSurfaceResidual
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasFiniteBiproducts (RationalSheaves S) :=
  HasFiniteBiproducts.of_hasFiniteProducts
local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) (ModuleCat.{0} ℚ)).isRightAdjoint
local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

private abbrev opTop {B : TopCat.{0}} (V : Opens B) := (Opens.toTopCat B).obj V

/-- A finite étale analytic cover of the common smooth open, presented
with its compact curve and finite map to the compact base. -/
structure CompactSurfaceCover {B : TopCat.{0}} (V : Opens B) where
  openCurve : TopCat.{0}
  compactCurve : TopCat.{0}
  [hausdorffC : T2Space openCurve]
  [hausdorffE : T2Space compactCurve]
  i : openCurve ⟶ compactCurve
  ν : openCurve ⟶ opTop V
  νbar : compactCurve ⟶ B
  comm : i ≫ νbar = ν ≫ V.inclusion'
  openEmbedding : Topology.IsOpenEmbedding i
  connectedBasis : HasConnectedPreimageBasis i
  covering : IsCoveringMap ν
  finiteFibres : ∀ y : opTop V, (ν ⁻¹' ({y} : Set (opTop V))).Finite
  closedMap : IsClosedMap νbar
  finiteCompactFibres : ∀ y : B, (νbar ⁻¹' ({y} : Set B)).Finite

attribute [instance] CompactSurfaceCover.hausdorffC CompactSurfaceCover.hausdorffE

variable {B : TopCat.{0}} {V : Opens B}

abbrev CompactSurfaceCover.coefficient (C : CompactSurfaceCover V) : RationalSheaves (opTop V) :=
  (rationalSheafPushforward C.ν).obj (constantRationalSheaf C.openCurve)

abbrev CompactSurfaceCover.cohomology (C : CompactSurfaceCover V) :=
  rationalSheafCohomology C.compactCurve 1 (constantRationalSheaf C.compactCurve)

def CompactSurfaceCover.compactRestriction (C : CompactSurfaceCover V) :
    C.cohomology ⟶ rationalSheafCohomology (opTop V) 1 C.coefficient :=
  compactCoverClass V C.i C.ν C.νbar C.comm C.openEmbedding C.covering C.finiteFibres C.closedMap
    C.finiteCompactFibres

theorem exists_compactRestriction_of_parabolic (C : CompactSurfaceCover V)
    (x : rationalSheafCohomology (opTop V) 1 C.coefficient)
    (hx : x ∈ parabolicImage V.inclusion' C.coefficient) :
    ∃ z : C.cohomology, C.compactRestriction z = x := by
  obtain ⟨y,hy⟩ := hx
  let fi := finiteCover_isClosedMap C.covering C.finiteFibres
  let e₀ := coverCompactCohomologyIso C.i V.inclusion' C.ν C.νbar C.comm fi C.finiteFibres
     C.closedMap C.finiteCompactFibres C.openEmbedding C.connectedBasis
  let e₁ := coverOpenCohomologyIso C.i V.inclusion' C.ν C.νbar C.comm fi C.finiteFibres
     C.closedMap C.finiteCompactFibres
  refine ⟨e₀.inv y, ?_⟩
  have hc := coverCompactCohomologyIso_inclusion C.i V.inclusion' C.ν C.νbar C.comm fi C.finiteFibres
    C.closedMap C.finiteCompactFibres C.openEmbedding C.connectedBasis
  have ht := ConcreteCategory.congr_hom hc (e₀.inv y)
  change e₁.hom (parabolicInclusion V.inclusion' C.coefficient (e₀.hom (e₀.inv y))) =
    restrictCohomology C.i C.openEmbedding 1 (e₀.inv y) at ht
  rw [show e₀.hom (e₀.inv y) = y from ConcreteCategory.congr_hom e₀.inv_hom_id y,
    show parabolicInclusion V.inclusion' C.coefficient y = x from hy] at ht
  change e₁.inv (restrictCohomology C.i C.openEmbedding 1 (e₀.inv y)) = x
  rw [← ht]
  exact ConcreteCategory.congr_hom e₁.hom_inv_id x

/-- A section of the sum of the surface coefficient maps yields one
cohomology class on each compact covering curve. -/
theorem exists_finite_compactSurfaceCover_lift {I : Type} [Fintype I]
    (C : I → CompactSurfaceCover V) {L : RationalSheaves (opTop V)}
    (b : ∀ i, (C i).coefficient ⟶ L) (s : ∀ i, L ⟶ (C i).coefficient)
    (h : ∑ i, s i ≫ b i = 𝟙 L)
    (x : rationalSheafCohomology (opTop V) 1 L) (hx : x ∈ parabolicImage V.inclusion' L) :
    ∃ z : ∀ i, (C i).cohomology,
      ∑ i, sheafCohomologyMap (b i) 1 ((C i).compactRestriction (z i)) = x := by
  classical
  obtain ⟨y,hy⟩ := hx
  have hPar (i : I) : sheafCohomologyMap (s i) 1 x ∈
      parabolicImage V.inclusion' (C i).coefficient := by
    refine ⟨parabolicCohomologyMap V.inclusion' (s i) y, ?_⟩
    have hn := ConcreteCategory.congr_hom (parabolicInclusion_naturality V.inclusion' (s i)) y
    change parabolicInclusion V.inclusion' (C i).coefficient (parabolicCohomologyMap V.inclusion' (s i) y) =
      sheafCohomologyMap (s i) 1 (parabolicInclusion V.inclusion' L y) at hn
    rw [show parabolicInclusion V.inclusion' L y = x from hy] at hn
    exact hn
  choose z hz using fun i => exists_compactRestriction_of_parabolic (C i) _ (hPar i)
  refine ⟨z,?_⟩
  let F := DerivedCategory.Plus.singleFunctor (RationalSheaves (opTop V)) 0 ⋙
    rationalHypercohomology (opTop V) 1
  let : F.Additive := by
    change (DerivedCategory.Plus.singleFunctor (RationalSheaves (opTop V)) 0 ⋙
      (rationalGlobalSections (opTop V)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) 1).Additive
    infer_instance
  have hF := congrArg F.map h
  rw [F.map_sum, F.map_id] at hF
  have hs := ConcreteCategory.congr_hom hF x
  change ((∑ i, F.map (s i ≫ b i)).hom) x = (𝟙 (F.obj L)) x at hs
  rw [show (∑ i, F.map (s i ≫ b i)).hom = ∑ i, (F.map (s i ≫ b i)).hom by simp,
    LinearMap.sum_apply, ConcreteCategory.id_apply] at hs
  calc
    _ = ∑ i, sheafCohomologyMap (b i) 1 (sheafCohomologyMap (s i) 1 x) :=
      Finset.sum_congr rfl (fun i _ => congrArg (sheafCohomologyMap (b i) 1) (hz i))
    _ = _ := by
      change (∑ i, F.map (b i) (F.map (s i) x)) = x
      simpa only [F.map_comp, ConcreteCategory.comp_apply] using hs

#print axioms exists_finite_compactSurfaceCover_lift

section SimultaneousCorrection

open Mumford.CurveDerivedPushforward Mumford.CurveLerayShift Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CurveParabolicLerayShift MumfordUpstream.CurveCompactCoverAffine
open MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.RationalOpenBaseChangeMate

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)

variable {X : TopCat.{0}} (f : X ⟶ B)

private abbrev X₀ := (Opens.map f).obj V
private abbrev f₀ := restrictedMap f V
private abbrev K := directImageConstant (f₀ f (V := V))
private abbrev c := hypercohomology_pushforwardIso (f₀ f (V := V)) 5 (constantRationalComplex (opTop (X₀ f (V := V))))

/-- The normalized open action of the compact surface correspondence.
Its shifted morphism is the same one defining the coefficient map. -/
def compactSurfaceCoverAction (C : CompactSurfaceCover V)
    (u : (directImageConstant C.ν)⟦(-4 : ℤ)⟧ ⟶ K f (V := V))
    (z : C.cohomology) : rationalSheafCohomology (opTop (X₀ f (V := V))) 5
      (constantRationalSheaf (opTop (X₀ f (V := V)))) :=
  (c f (V := V)).hom (shiftedCohomologyMap 4 1 u
    ((hypercohomology_pushforwardIso C.ν 1 (constantRationalComplex C.openCurve)).inv
      (restrictCohomology C.i C.openEmbedding 1 z)))

private abbrev surfaceCoefficient (C : CompactSurfaceCover V)
    (u : (directImageConstant C.ν)⟦(-4 : ℤ)⟧ ⟶ K f (V := V)) :=
  finiteCoverSurfaceCoefficient C.ν (finiteCover_isClosedMap C.covering C.finiteFibres) C.finiteFibres u

/-- Subtracting the compact surface correspondences simultaneously
eliminates the Tate quotient of the first Leray term. -/
theorem exists_finiteSurfaceCorrection_firstLeray
    {I : Type} [Fintype I] (C : I → CompactSurfaceCover V)
    (u : ∀ i, (directImageConstant (C i).ν)⟦(-4 : ℤ)⟧ ⟶ K f (V := V))
    (r : directImageConstant f ⟶ ((t B).truncLE 4).obj (directImageConstant f))
    (hr : ((t B).truncLEι 4).app (directImageConstant f) ≫ r = 𝟙 _)
    {L : RationalSheaves (opTop V)} (a : (h (opTop V) 4).obj (K f (V := V)) ⟶ L)
    (s : ∀ i, L ⟶ (C i).coefficient)
    (hs : ∑ i, s i ≫ surfaceCoefficient f (C i) (u i) ≫ a = 𝟙 L)
    (x : rationalSheafCohomology X 5 (constantRationalSheaf X))
    (hx : lerayEdge (f₀ f (V := V)) 5
      (restrictCohomology (X₀ f (V := V)).inclusion' (X₀ f (V := V)).isOpenEmbedding 5 x) = 0) :
    ∃ (z : ∀ i, (C i).cohomology)
      (w : (H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K f (V := V)))),
      lerayStepOne (f₀ f (V := V)) 5 w =
        restrictCohomology (X₀ f (V := V)).inclusion' (X₀ f (V := V)).isOpenEmbedding 5 x -
          ∑ i, compactSurfaceCoverAction f (C i) (u i) (z i) ∧
      sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K f (V := V)) w) = 0 ∧
      (firstStepToDegreeOne (opTop V) 4).app (K f (V := V)) w ∈
        parabolicImage V.inclusion' ((h (opTop V) 4).obj (K f (V := V))) := by
  classical
  let d := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
  let x₀ := d.inv x
  let R := restrictCohomology (X₀ f (V := V)).inclusion' (X₀ f (V := V)).isOpenEmbedding 5
  have hx0 : d.hom x₀ = x := ConcreteCategory.congr_hom d.inv_hom_id x
  have hres := ConcreteCategory.congr_hom (compactToOpenLerayRestriction_eq_totalRestriction f V 5) x₀
  change (c f (V := V)).hom (compactToOpenLerayRestriction f V 5 x₀) = R (d.hom x₀) at hres
  rw [hx0] at hres
  have hEdge : lerayEdge (f₀ f (V := V)) 5 ((c f (V := V)).hom
      (compactToOpenLerayRestriction f V 5 x₀)) = 0 := by rwa [hres]
  obtain ⟨y,hy,hp⟩ := compactKernel_mem_parabolicH1 f V r hr x₀ hEdge
  let A := (h (opTop V) 4).obj (K f (V := V))
  let step := (firstStepToDegreeOne (opTop V) 4).app (K f (V := V))
  let b (i : I) : (C i).coefficient ⟶ L := surfaceCoefficient f (C i) (u i) ≫ a
  have hyR : lerayStepOne (f₀ f (V := V)) 5 y = R x := by
    change (c f (V := V)).hom ((H (opTop V) 5).map
      (((t (opTop V)).truncLEι 4).app (K f (V := V))) y) = _
    rw [← hy]
    exact hres
  have hEq := ConcreteCategory.congr_hom (coverLiftDegreeOne_eq_firstStep f V) y
  change (parabolicLayerCohomologyShiftIso V.inclusion' 4 A).hom
    ((H (opTop V) 5).map (openLerayLayerFour f V) y) = step y at hEq
  have hp' : step y ∈ parabolicImage V.inclusion' A := hEq ▸ hp
  obtain ⟨l,hl⟩ := hp'
  have hPar : sheafCohomologyMap a 1 (step y) ∈ parabolicImage V.inclusion' L := by
    refine ⟨parabolicCohomologyMap V.inclusion' a l, ?_⟩
    have e := ConcreteCategory.congr_hom (parabolicInclusion_naturality V.inclusion' a) l
    change parabolicInclusion V.inclusion' L (parabolicCohomologyMap V.inclusion' a l) =
      sheafCohomologyMap a 1 (parabolicInclusion V.inclusion' A l) at e
    rw [show parabolicInclusion V.inclusion' A l = step y from hl] at e
    exact e
  obtain ⟨z,hz⟩ := exists_finite_compactSurfaceCover_lift C b s hs _ hPar
  have hOne (i : I) := exists_finiteCover_firstLeray (C i).ν
    (finiteCover_isClosedMap (C i).covering (C i).finiteFibres) (C i).finiteFibres (u i)
    ((C i).compactRestriction (z i))
  choose w hw hwC using hOne
  have hAct (i : I) : lerayStepOne (f₀ f (V := V)) 5 (w i) =
      compactSurfaceCoverAction f (C i) (u i) (z i) := by
    have hf := compactCoverClass_as_native_restriction V (C i).i (C i).ν (C i).νbar
      (C i).comm (C i).openEmbedding (C i).covering (C i).finiteFibres
      (C i).closedMap (C i).finiteCompactFibres (z i)
    change (H (opTop V) 1).map _ ((C i).compactRestriction (z i)) = _ at hf
    exact congrArg (c f (V := V)).hom ((hw i).trans (congrArg (shiftedCohomologyMap 4 1 (u i)) hf))
  have hC (i : I) : sheafCohomologyMap a 1 (step (w i)) =
      sheafCohomologyMap (b i) 1 ((C i).compactRestriction (z i)) := by
    change sheafCohomologyMap a 1 ((firstStepToDegreeOne (opTop V) 4).app (K f (V := V)) (w i)) = _
    rw [hwC i]
    let G := DerivedCategory.Plus.singleFunctor (RationalSheaves (opTop V)) 0 ⋙ H (opTop V) 1
    exact (ConcreteCategory.congr_hom (G.map_comp (surfaceCoefficient f (C i) (u i)) a) _).symm
  have hWi (i : I) : step (w i) ∈ parabolicImage V.inclusion' A := by
    let aᵢ := surfaceCoefficient f (C i) (u i)
    have hc := compactCoverClass_mem_parabolic V (C i).i (C i).ν (C i).νbar (C i).comm
      (C i).openEmbedding (C i).connectedBasis (C i).covering (C i).finiteFibres
      (C i).closedMap (C i).finiteCompactFibres (z i)
    obtain ⟨q,hq⟩ := hc
    refine ⟨parabolicCohomologyMap V.inclusion' aᵢ q,?_⟩
    have hn := ConcreteCategory.congr_hom (parabolicInclusion_naturality V.inclusion' aᵢ) q
    change parabolicInclusion V.inclusion' A (parabolicCohomologyMap V.inclusion' aᵢ q) =
      sheafCohomologyMap aᵢ 1 (parabolicInclusion V.inclusion' (C i).coefficient q) at hn
    rw [show parabolicInclusion V.inclusion' (C i).coefficient q = (C i).compactRestriction (z i) from hq] at hn
    exact hn.trans (hwC i).symm
  let y₀ : (H (opTop V) 5).obj (((t (opTop V)).truncLT 5).obj (K f (V := V))) := y
  refine ⟨z,y₀ - ∑ i, w i,?_,?_,?_⟩
  · change (lerayStepOne (f₀ f (V := V)) 5).hom (y₀ - ∑ i, w i) = _
    rw [map_sub, map_sum, hyR]
    exact congrArg (R x - ·) (Finset.sum_congr rfl (fun i _ => hAct i))
  · change (sheafCohomologyMap a 1).hom (step.hom (y₀ - ∑ i, w i)) = 0
    rw [map_sub, map_sum, map_sub, map_sum]
    change sheafCohomologyMap a 1 (step y) - ∑ i, sheafCohomologyMap a 1 (step (w i)) = 0
    rw [show (∑ i, sheafCohomologyMap a 1 (step (w i))) = _ from
      Finset.sum_congr rfl (fun i _ => hC i), hz, sub_self]
  · change step.hom (y₀ - ∑ i, w i) ∈ parabolicImage V.inclusion' A
    rw [map_sub, map_sum]
    exact (parabolicImage V.inclusion' A).sub_mem ⟨l,hl⟩
      ((parabolicImage V.inclusion' A).sum_mem (fun i _ => hWi i))

#print axioms exists_finiteSurfaceCorrection_firstLeray

end SimultaneousCorrection

end
end MumfordUpstream.CurveFiniteSurfaceLeray
