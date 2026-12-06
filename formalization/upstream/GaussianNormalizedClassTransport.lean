import MumfordUpstream.GaussianNormalizedHilbertPointTopology
import MumfordUpstream.CurveFibreContinuationReadouts
import MumfordUpstream.ContractibleChartNeighborhoods
import MumfordUpstream.GaussianClassicalLocalSystems
import MumfordUpstream.FlatHilbertSurfaceTransport
import Mathlib.Geometry.Manifold.HasGroupoid

/-! A single Betti class on the normalized Hilbert multisection
transports the two original degree-four fibre classes. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk Mumford.FiberLocalSystem
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.PointedFiniteCurveNormalization
open MumfordUpstream.CurveSmoothRelativeProductModel MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev A := gaussianAffineParameterLine
private abbrev L := compactPeriodParameterLine
private abbrev V (d : ℂ[X]) := (gaussianPrincipalParameterOpen d).opensRange
private instance : IsIntegral A.left :=
  inferInstanceAs (IsIntegral (Spec (.of ℂ[X])))
private instance : IsSeparated L.hom :=
  inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))

private theorem contractibleOnCurveOpen (E : Variety) (U : Opens (schemeComplexPoints E.toOver))
    (t : U) (W : Opens U) (ht : t ∈ W) :
    ∃ (V : Opens U) (htV : t ∈ V), V ≤ W ∧
      Nonempty (ContinuousMap.Homotopy (.const V ⟨t,htV⟩) (.id V)) := by
  let : Nonempty U := ⟨t⟩
  let : ChartedSpace E.analyticModel (schemeComplexPoints E.toOver) :=
    inferInstanceAs (ChartedSpace E.analyticModel E.analyticSpace)
  let : ChartedSpace (schemeComplexPoints E.toOver) U :=
    U.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace E.analyticModel U :=
    ChartedSpace.comp E.analyticModel (schemeComplexPoints E.toOver) U
  exact exists_contractible_chart_neighborhood E.analyticModel t W ht

private def movedFibre {X S : TopCat.{0}} (f : X ⟶ S) {x y : S} (h : x = y)
    (F : TopCat.{0}) (e : F ≃ₜ fiberSpace f y) : F ≃ₜ fiberSpace f x :=
  Eq.ndrec (motive := fun s => F ≃ₜ fiberSpace f s) e h.symm

private def movedStalk {X S : TopCat.{0}} (f : X ⟶ S) {x y : S} (h : x = y)
    (n : ℕ) (w : directImageStalk f n y) : directImageStalk f n x :=
  Eq.ndrec (motive := fun s => ↑(directImageStalk f n s)) w h.symm

private theorem movedFibre_inclusion {X S : TopCat.{0}} (f : X ⟶ S) {x y : S} (h : x = y)
    (F : TopCat.{0}) (e : F ≃ₜ fiberSpace f y) (t : F) :
    fiberInclusion f x (movedFibre f h F e t) = fiberInclusion f y (e t) := by
  subst x
  rfl

private theorem movedReadout {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (J : InjectiveResolution (constantRationalSheaf X)) {x y : S} (h : x = y)
    (F : Variety) (e : F.analyticSpace ≃ₜ fiberSpace f y) (w : directImageStalk f 4 y) :
    flatHilbertFibreReadout f J x F (movedFibre f h (TopCat.of F.analyticSpace) e) (movedStalk f h 4 w) =
      flatHilbertFibreReadout f J y F e w := by
  subst x
  rfl

private theorem flatReadout_isIso {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (J : InjectiveResolution (constantRationalSheaf X)) (s : S)
    (F : Variety) (e : F.analyticSpace ≃ₜ fiberSpace f s)
    (h : ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S) (hs : s ∈ U),
      U ≤ V ∧ Nonempty (ProductChart f s U hs)) :
    IsIso (flatHilbertFibreReadout f J s F e) := by
  let : IsIso (derivedStalkToFiberBetti f J 4 s) := derivedStalkToFiberBetti_isIso f J 4 s h
  let e₀ : TopCat.of F.analyticSpace ≅ fiberSpace f s := TopCat.isoOfHomeo e
  let : IsIso (PB e₀.hom 4) := by
    change IsIso ((Functor.singularCohomologyFunctor Q 4).map e₀.hom.op)
    exact ((Functor.singularCohomologyFunctor Q 4).mapIso e₀.op).isIso_hom
  change IsIso (derivedStalkToFiberBetti f J 4 s ≫ PB e₀.hom 4)
  infer_instance

private theorem transportedReadout_fixedEndpoints {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (J : InjectiveResolution (constantRationalSheaf X)) (τ : LocalSystemPathTransport (flatFamilyR4 f))
    {s₀ s₁ t₀ t₁ : S} (h₀ : t₀ = s₀) (h₁ : t₁ = s₁)
    (η : Path.Homotopic.Quotient t₀ t₁) (F : Variety) (e : F.analyticSpace ≃ₜ fiberSpace f s₁)
    (w₀ : directImageStalk f 4 s₀) (w₁ : directImageStalk f 4 s₁)
    (hT : τ.along η (movedStalk f h₀ 4 w₀) = movedStalk f h₁ 4 w₁) :
    ∃ r : Path.Homotopic.Quotient s₀ s₁,
      flatHilbertFibreReadout f J s₁ F e (τ.along r w₀) = flatHilbertFibreReadout f J s₁ F e w₁ := by
  subst t₀
  subst t₁
  exact ⟨η, congrArg (flatHilbertFibreReadout f J s₁ F e) hT⟩

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {B₀ : DimensionCycleSupport F₀.F 2}
  (M : GaussianSurfaceMultisection Y F₀ g B₀) (d : ℂ[X])
  {E : Variety} (b : E.toOver ⟶ L)
  (i : normalizedCurveOverComplex (hilbertCurveMap M.hilbertFamily M.component M.multisection) ⟶ E.toOver)

private abbrev T := gaussianNormalizedHilbertSource Y M d
private abbrev Z := gaussianNormalizedHilbertTotal Y M d
private abbrev C := gaussianNormalizedHilbertCompactAnalyticBase d b
private abbrev U := gaussianPrincipalAnalyticParameter d
private abbrev S := (Opens.toTopCat (schemeComplexPointsFunctor.obj L)).obj (U d)
private abbrev W := gaussianPrincipalTotalSpace Y d
private abbrev f := gaussianPrincipalRestrictedMap Y d
private abbrev j := normalizedHilbertClassifyingMap M.hilbertFamily M.component M.multisection d
private abbrev base := hilbertCurveProjection A.hom (gaussianFiniteFamily Y) (T Y M d)

variable (h : IsPullback (normalizedCurveToAffine (hilbertCurveMap M.hilbertFamily M.component M.multisection)).left
  i.left finiteParameterChartOver.left b.left)

include h in
theorem gaussianNormalizedClassTransport
    [IsFinite (hilbertCurveMap M.hilbertFamily M.component M.multisection)]
    [IsIntegral (gaussianNormalizedHilbertBase Y M d).left]
    [Smooth (gaussianNormalizedHilbertBase Y M d).hom]
    [IsNoetherian (gaussianNormalizedHilbertBase Y M d).left]
    [IsIntegral (Z Y M d).left] [Smooth (Z Y M d).hom] [IsNoetherian (Z Y M d).left]
    [MetrizableSpace (schemeComplexPoints (Z Y M d))]
    [LocallyPathConnectedSpace (W Y d)] [StronglyLocallyContractibleSpace (W Y d)] [MetrizableSpace (W Y d)]
    (degree : ClassicalProjectiveHilbertDimension)
    (hη : genericPoint A.left ∈ Set.range (hilbertCurveMap M.hilbertFamily M.component M.multisection))
    (hBase : TranscendenceDimension.schemeTranscendenceDimension (gaussianNormalizedHilbertBase Y M d).hom = 1)
    (hDim : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension (Z Y M d).hom)
    (hSmooth : Smooth (base Y M d).left)
    (J : InjectiveResolution (constantRationalSheaf (W Y d)))
    (τ : LocalSystemPathTransport (flatFamilyR4 (f Y d))) (hτ : IsLocalSectionTransport τ)
    (hChart : ContractibleProductChartBasis (f Y d))
    (hProducts : HasBasePreservingProductCharts (f Y d))
    (c : Bool → ℂ) (hc : ∀ e, schemeComplexPoints.underlying (finiteParameterPoint (c e)) ∈ V d)
    (F : ∀ e, GaussianSmoothFibre Y (c e))
    (s : ∀ e, Over.mk (gaussianFiniteFamilyPoint (c e)) ⟶ T Y M d)
    (a : ∀ e, Over.mk (gaussianFiniteFamilyPoint (c e)) ⟶ M.hilbertFamily.parameter)
    (ha : ∀ e, s e ≫ j Y M d = a e) :
    let x := fun e => gaussianAnalyticFibreParameter d (c e) (hc e)
    let β := fun e => gaussianSmoothFibreAnalyticComparison Y d (c e) (hc e) (F e)
    let γ := fun e => hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint (c e)) (F e).hilbertFibreIso
      (F e).dimension (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) (a e) M.hilbertFamily.universal)
    ∀ w : directImageStalk (f Y d) 4 (x false),
      flatHilbertFibreReadout (f Y d) J (x false) (F false).F (β false) w = γ false →
      ∃ r : Path.Homotopic.Quotient (x false) (x true),
        flatHilbertFibreReadout (f Y d) J (x true) (F true).F (β true) (τ.along r w) = γ true := by
  intro x β γ w hw
  let s₀ (e : Bool) := hilbertCurvePoint (gaussianAffinePoint (c e)).w (s e)
  let α := normalizedHilbertPointInCompactOpen Y M d b i h
  let t (e : Bool) := α (s₀ e)
  let b' := gaussianNormalizedHilbertAnalyticBaseMap d b
  let q := gaussianNormalizedHilbertCompactAnalyticProjection Y d b
  let p' := gaussianNormalizedHilbertAnalyticTotalMap Y d b
  have hz (e : Bool) : b' (t e) = x e := normalizedHilbertCompactParameter_eq Y M d b i h (c e) (hc e) (s e)
  let e' (e : Bool) := movedFibre (f Y d) (hz e) (TopCat.of (F e).F.analyticSpace) (β e)
  let E' : TopCat.of (schemeComplexPoints (Z Y M d)) ≅
      TopCat.of (gaussianNormalizedHilbertCompactAnalyticTotal Y d b) :=
    TopCat.isoOfHomeo (normalizedHilbertAmbientHomeomorph Y M d b i h)
  let v (e : Bool) := hilbertCurveFibreMap A.hom (gaussianAffinePoint (c e)).w (s e) (F e).F
    (F e).hilbertFibreIso (F e).hilbertFibreIso_over
  let u (e : Bool) := schemeComplexPointsFunctor.map (v e) ≫ E'.hom
  have hp (e : Bool) : u e ≫ p' = (TopCat.isoOfHomeo (e' e)).hom ≫ fiberInclusion (f Y d) (b' (t e)) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro y
    change p' (u e y) = fiberInclusion (f Y d) (b' (t e)) (e' e y)
    have hv := movedFibre_inclusion (f Y d) (hz e) (TopCat.of (F e).F.analyticSpace) (β e) y
    exact (normalizedHilbertFibrePoint_family Y M d b i h (c e) (hc e) (F e) (s e) y).trans hv.symm
  have hq (e : Bool) (y : (F e).F.analyticSpace) : q (u e y) = t e :=
    normalizedHilbertFibrePoint_parameter Y M d b i h (c e) (F e) (s e) y
  let z₀ := hilbertCurveGlobalClass A.hom M.hilbertFamily.universal (j Y M d) hDim
  let z := PB E'.inv 4 z₀
  have hzC (e : Bool) : PB (u e) 4 z = γ e := by
    change PB (schemeComplexPointsFunctor.map (v e) ≫ E'.hom) 4 (PB E'.inv 4 z₀) = _
    have hId : schemeComplexPointsFunctor.map (v e) ≫ E'.hom ≫ E'.inv =
        schemeComplexPointsFunctor.map (v e) :=
      (congrArg (fun f => schemeComplexPointsFunctor.map (v e) ≫ f) E'.hom_inv_id).trans
        (Category.comp_id _)
    rw [← ConcreteCategory.comp_apply, ← Functor.singularCohomologyPullback_comp,
      Category.assoc, hId]
    exact gaussianNormalizedHilbertGlobalClass_restrict Y M d degree hBase hDim hSmooth
      (c e) (F e) (s e) (a e) (ha e)
  let : LocallyPathConnectedSpace (S d) := gaussianPrincipalParameter_locallyPathConnected d
  have hBasis (s : U d) (V : Opens (U d)) (hs : s ∈ V) :
      ∃ (U' : Opens (U d)) (hs' : s ∈ U'), U' ≤ V ∧ Nonempty (ProductChart (f Y d) s U' hs') := by
    obtain ⟨U', hs', hU', _, hC⟩ := hChart s V hs
    exact ⟨U', hs', hU', hC s hs'⟩
  let hF (s : U d) := stalkToFiberBetti_isIso (f Y d) s 4 (hBasis s)
  let : IsIso (flatHilbertFibreReadout (f Y d) J (x true) (F true).F (β true)) :=
    flatReadout_isIso (f Y d) J (x true) (F true).F (β true) (hBasis (x true))
  let w₁ := (asIso (flatHilbertFibreReadout (f Y d) J (x true) (F true).F (β true))).inv (γ true)
  have hw₁ : flatHilbertFibreReadout (f Y d) J (x true) (F true).F (β true) w₁ = γ true :=
    ConcreteCategory.congr_hom (asIso (flatHilbertFibreReadout (f Y d) J (x true) (F true).F (β true))).inv_hom_id _
  obtain ⟨D₀⟩ := relativeProductOpen_cartesianComplexPoints b Y.parameter (U d)
  let D : CartesianFibreSquare (f Y d) q p' b' := D₀
  have hSquare : p' ≫ f Y d = q ≫ b' :=
    mapOnOpens_comm (relativeProductAnalyticSquare b Y.parameter) (le_refl (C d b))
  let : PathConnectedSpace (schemeComplexPoints (gaussianNormalizedHilbertBase Y M d)) :=
    normalizedHilbertSource_pathConnected M.hilbertFamily M.component M.multisection hη d (s₀ false)
  let η : Path.Homotopic.Quotient (t false) (t true) :=
    Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath (s₀ false) (s₀ true)).map α.continuous)
  have hTransport := transport_of_totalFibreClass_readouts (X := W Y d) (S := S d) (f := f Y d) hSquare D J 4
    (directImage_hasLocalGermBasis (f Y d) J 4 hChart) τ hτ z hProducts (contractibleOnCurveOpen E (C d b)) hF η
    (e' false) (e' true) (u false) (u true) (hp false) (hp true) (hq false) (hq true)
    (movedStalk (f Y d) (hz false) 4 w) (movedStalk (f Y d) (hz true) 4 w₁)
    (((movedReadout (f Y d) J (hz false) (F false).F (β false) w).trans hw).trans (hzC false).symm)
    (((movedReadout (f Y d) J (hz true) (F true).F (β true) w₁).trans hw₁).trans (hzC true).symm)
  obtain ⟨r, hr⟩ := transportedReadout_fixedEndpoints (f Y d) J τ (hz false) (hz true)
    (η.map b'.hom) (F true).F (β true) w w₁ hTransport
  exact ⟨r, hr.trans hw₁⟩

#print axioms gaussianNormalizedClassTransport

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
