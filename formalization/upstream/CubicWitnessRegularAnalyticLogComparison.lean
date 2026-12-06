import MumfordUpstream.CubicWitnessLogToRegularAnalyticTerms
import MumfordUpstream.CubicWitnessRegularAnalyticToCommon
import MumfordUpstream.PositiveCochainDerivedDirectImage
import MumfordUpstream.CochainMapThroughTermwiseMono
import MumfordUpstream.CochainComponentMonomorphism
import MumfordUpstream.AdditiveToHolomorphicPushforwardReadout
import MumfordUpstream.CubicWitnessRegularLogAnalyticCoefficientNormalization
import MumfordUpstream.CubicWitnessStrictOriginalOrdinaryCoefficients

/-! The analytic regular-pair comparison of the compact log terms,
with the two actual coefficient identities that determine its cochain map. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open Mumford.DeligneIntersectionComplex MumfordUpstream.TwoTermResidueSequence
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000
set_option maxRecDepth 12000

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev Z := witnessRegularAmbientOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev G := i.ker
private abbrev J := witnessOriginalComplementInRegular
private abbrev U := witnessOriginalComplementOver
private abbrev V := TopCat.of (schemeComplexPoints U)
private abbrev W := TopCat.of (schemeComplexPoints Z)
private abbrev b := schemeComplexPointsFunctor.map J
private abbrev P {T Y : TopCat.{0}} (f : T ⟶ Y) := TopCat.Sheaf.pushforward B f

local instance regularAnalyticLogNonempty : Nonempty Z.left :=
  Nonempty.map i (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance regularAnalyticLogCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance regularAnalyticLogIntegral : IsIntegral Z.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance regularAnalyticLogPushforwardZero {T Y : TopCat.{0}} (f : T ⟶ Y) :
    (P f).PreservesZeroMorphisms := ⟨by intros; rfl⟩

private abbrev Pp {T Y : TopCat.{0}} (f : T ⟶ Y) :=
  letI : (P f).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero f
  (P f).mapCochainComplexPlus

theorem witnessRegularLogBoundary_disjoint (x : G.subscheme) :
    G.subschemeι x ∉ J.left.opensRange := by
  have hh : Set.range G.subschemeι = Set.range i := by
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.Hom.support_ker,
      i.isClosedEmbedding.isClosed_range.closure_eq]
  obtain ⟨y,hy⟩ : G.subschemeι x ∈ Set.range i := hh ▸ Set.mem_range_self x
  exact hy ▸ witnessOriginalComplementInRegular_disjoint y

private abbrev I := witnessOriginalRegularLogBoundary_invertible
private abbrev m (q : ℕ) :=
  analyticCartierLogOrdinaryTermMap J G.subschemeι I witnessRegularLogBoundary_disjoint q
private abbrev A (q : ℕ) := analyticCartierLogAdditiveTerm (Y := Z) G.subschemeι I q
private abbrev stalk (x : W) := TopCat.Sheaf.forget B W ⋙ TopCat.Presheaf.stalkFunctor B x
private abbrev H := Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel U) V
private abbrev L := additiveHolomorphicPlus V (RegularSmoothness.NativeModel U)

variable [∀ q, Mono (m q)]
  (hd : ∀ (q : ℕ) (x : W) (s : (stalk x).obj (A q)),
    ∃ t : (stalk x).obj (A (q+1)),
      (stalk x).map (m (q+1)) t =
        (stalk x).map (m q ≫ (analyticOpenHolomorphicCochains J).d q (q+1)) s)

private abbrev nativeLog := analyticCartierLogCochain J G.subschemeι I witnessRegularLogBoundary_disjoint hd
private abbrev nativeIncl := analyticCartierLogCochainInclusion J G.subschemeι I witnessRegularLogBoundary_disjoint hd

/-- The native Cartier log differential is realized in the ordinary
holomorphic complex of the original regular complement. -/
def witnessRegularAnalyticLogOrdinaryPlus :
    positiveComplex (nativeLog hd) ⟶ (Pp b).obj L := by
  let P₀ := P b
  let F := complexSheafUnderlying V
  letI : P₀.Additive := ⟨by intros; rfl⟩
  letI : F.Additive := complexSheafUnderlying_additive V
  letI : P₀.PreservesZeroMorphisms := regularAnalyticLogPushforwardZero b
  letI : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let Q := (F.mapHomologicalComplex (.up ℕ)).obj H
  let e := Complex.Extension.mapExtendIso P₀ E Q
  let e' := Complex.Extension.mapExtendIso F E H
  exact ⟨extendMap (nativeIncl hd) E ≫ e.inv ≫ ((P₀.mapHomologicalComplex (.up ℤ)).map e'.inv)⟩

theorem witnessRegularAnalyticLogOrdinaryPlus_mono (k : ℤ) :
    Mono ((witnessRegularAnalyticLogOrdinaryPlus hd).hom.f k) := by
  let P₀ := P b
  let F := complexSheafUnderlying V
  letI : P₀.Additive := ⟨by intros; rfl⟩
  letI : F.Additive := complexSheafUnderlying_additive V
  letI : P₀.PreservesZeroMorphisms := regularAnalyticLogPushforwardZero b
  letI : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let Q := (F.mapHomologicalComplex (.up ℕ)).obj H
  let e := Complex.Extension.mapExtendIso P₀ E Q
  let e' := Complex.Extension.mapExtendIso F E H
  change Mono ((extendMap (nativeIncl hd) E ≫ e.inv ≫ ((P₀.mapHomologicalComplex (.up ℤ)).map e'.inv)).f k)
  rw [comp_f,comp_f]
  let : ∀ q, Mono ((nativeIncl hd).f q) := fun q => inferInstanceAs (Mono (m q))
  let : Mono ((extendMap (nativeIncl hd) E).f k) := extendMap_termwise_mono E (nativeIncl hd) k
  let T := HomologicalComplex.eval (W.Sheaf B) (.up ℤ) k
  let : IsIso (e.inv.f k) := ((T.mapIso e).symm).isIso_hom
  let e'' := (P₀.mapHomologicalComplex (.up ℤ)).mapIso e'
  let : IsIso (((P₀.mapHomologicalComplex (.up ℤ)).map e'.inv).f k) := ((T.mapIso e'').symm).isIso_hom
  let x := (extendMap (nativeIncl hd) E).f k
  let y := e.inv.f k
  let z := ((P₀.mapHomologicalComplex (.up ℤ)).map e'.inv).f k
  have : Mono (y ≫ z) := mono_comp y z
  exact mono_comp x (y ≫ z)

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev a := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
private abbrev u := witnessOriginalFullToCompactZariski h₀ h₁ hA hdet D hD
private abbrev H' := (Pp (a h₀ h₁ hA hdet D hD)).obj (positiveComplex (nativeLog hd))
private abbrev L' := (Pp (u h₀ h₁ hA hdet D hD)).obj L

/-- The same regular comparison after the direct image to the compact
Zariski ambient. -/
def witnessRegularAnalyticLogOrdinaryOnCompact :
    H' hd h₀ h₁ hA hdet D hD ⟶ L' h₀ h₁ hA hdet D hD := by
  let a₀ := a h₀ h₁ hA hdet D hD
  let e := additivePushforwardComposition b a₀
  letI : (P b).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero b
  letI : (P a₀).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero a₀
  letI : (P (b ≫ a₀)).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero (b ≫ a₀)
  exact (Pp a₀).map (witnessRegularAnalyticLogOrdinaryPlus hd) ≫
    (mapCochainComplexPlusCompNatIso (P b) (P a₀) e).hom.app L

theorem witnessRegularAnalyticLogOrdinaryOnCompact_mono (k : ℤ) :
    Mono ((witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD).hom.f k) := by
  let a₀ := a h₀ h₁ hA hdet D hD
  let e := additivePushforwardComposition b a₀
  letI : (P b).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero b
  letI : (P a₀).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero a₀
  letI : (P (b ≫ a₀)).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero (b ≫ a₀)
  let v := witnessRegularAnalyticLogOrdinaryPlus hd
  let w := (mapCochainComplexPlusCompNatIso (P b) (P a₀) e).app L
  change Mono (((Pp a₀).map v ≫ w.hom).hom.f k)
  change Mono (((P a₀).map (v.hom.f k)) ≫ w.hom.hom.f k)
  let : Mono (v.hom.f k) := witnessRegularAnalyticLogOrdinaryPlus_mono hd k
  let : Mono ((P a₀).map (v.hom.f k)) := additiveSheafPushforward_mono a₀ (v.hom.f k)
  infer_instance

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev T := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev J' := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev H₀ := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD (J' h₀ h₁ hA hdet D hD hForm)
private abbrev hB := witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hD hForm
private abbrev d₀ := cartierLogDifferentialOnBasis (Z := Y h₀ h₁ hA hdet D hD) (I := T h₀ h₁ hA hdet D hD)
  (H₀ h₀ h₁ hA hdet D hD hForm) 4 (hB h₀ h₁ hA hdet D hD hForm)
private abbrev R := (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).X₂
private abbrev F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf
private abbrev ω := witnessCompactLogToRegularAnalyticTerm h₀ h₁ hA hdet D hD (J' h₀ h₁ hA hdet D hD hForm)

private def compactTermToAnalyticLog (q : ℕ) :
    (F h₀ h₁ hA hdet D hD).obj
      (cartierLogModule (Y h₀ h₁ hA hdet D hD) (T h₀ h₁ hA hdet D hD).subschemeι q
        (H₀ h₀ h₁ hA hdet D hD hForm)) ⟶ (H' hd h₀ h₁ hA hdet D hD).obj.X (q : ℤ) :=
  ω h₀ h₁ hA hdet D hD hForm q ≫
    (P (a h₀ h₁ hA hdet D hD)).map ((nativeLog hd).extendXIso E (show E.f q = (q : ℤ) by simp [E])).inv

private abbrev degreeReadOnCompact (q : ℕ) :=
  (P (u h₀ h₁ hA hdet D hD)).map
    (additiveHolomorphicDegreeRead (M := (V : Type)) (E := RegularSmoothness.NativeModel U) q).hom

theorem witnessCompactLog_regularAnalyticTerm_read (q : ℕ) :
    compactTermToAnalyticLog hd h₀ h₁ hA hdet D hD hForm q ≫
      (witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD).hom.f (q : ℤ) ≫
      degreeReadOnCompact h₀ h₁ hA hdet D hD q =
    ω h₀ h₁ hA hdet D hD hForm q ≫ (P (a h₀ h₁ hA hdet D hD)).map (m q) := by
  let a₀ := a h₀ h₁ hA hdet D hD
  let G₀ := P a₀
  let K := nativeLog hd
  let g := nativeIncl hd
  let k := (q : ℤ)
  let s : E.f q = (q : ℤ) := by simp [E]
  let eK := K.extendXIso E s
  let v := witnessRegularAnalyticLogOrdinaryPlus hd
  let e := additivePushforwardComposition b a₀
  letI : (P b).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero b
  letI : G₀.PreservesZeroMorphisms := regularAnalyticLogPushforwardZero a₀
  letI : (P (b ≫ a₀)).PreservesZeroMorphisms := regularAnalyticLogPushforwardZero (b ≫ a₀)
  let w := (mapCochainComplexPlusCompNatIso (P b) G₀ e).app L
  let r := additiveHolomorphicDegreeRead (M := (V : Type)) (E := RegularSmoothness.NativeModel U) q
  have h : eK.inv ≫ v.hom.f k ≫ (P b).map r.hom = m q :=
    additiveToHolomorphicPushforward_f_read (X := V) (Y := W) b (RegularSmoothness.NativeModel U) g q
  change (ω h₀ h₁ hA hdet D hD hForm q ≫ G₀.map eK.inv) ≫
    ((Pp a₀).map v ≫ w.hom).hom.f k ≫ (P (b ≫ a₀)).map r.hom = _
  change (ω h₀ h₁ hA hdet D hD hForm q ≫ G₀.map eK.inv) ≫
    (G₀.map (v.hom.f k) ≫ w.hom.hom.f k) ≫ (P (b ≫ a₀)).map r.hom = _
  have hcmp : w.hom.hom.f k ≫ (P (b ≫ a₀)).map r.hom = G₀.map ((P b).map r.hom) := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext O
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  simp only [Category.assoc]
  rw [hcmp,← G₀.map_comp,← G₀.map_comp,h]

private abbrev toTwoTerm := (eqToHom (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm)).hom

def witnessCompactLogFourToRegularAnalytic :
    (R h₀ h₁ hA hdet D hD hForm).obj.X 4 ⟶ (H' hd h₀ h₁ hA hdet D hD).obj.X 4 :=
  (toTwoTerm h₀ h₁ hA hdet D hD hForm).f 4 ≫ (twoTermPreviousTermIso (d₀ h₀ h₁ hA hdet D hD hForm) 5).hom ≫
    compactTermToAnalyticLog hd h₀ h₁ hA hdet D hD hForm 4

def witnessCompactLogFiveToRegularAnalytic :
    (R h₀ h₁ hA hdet D hD hForm).obj.X 5 ⟶ (H' hd h₀ h₁ hA hdet D hD).obj.X 5 :=
  (toTwoTerm h₀ h₁ hA hdet D hD hForm).f 5 ≫ (twoTermLastTermIso (d₀ h₀ h₁ hA hdet D hD hForm) 5).hom ≫
    compactTermToAnalyticLog hd h₀ h₁ hA hdet D hD hForm 5

private theorem precompAnalyticCoefficient {C : Type*} [Category C]
    {A B D E G K N O : C} (r : A ⟶ B) (f : B ⟶ D) (i : D ⟶ E)
    (c : E ⟶ G) (m : G ⟶ K) (d : K ⟶ N)
    (e : A ⟶ O) (s : O ⟶ E) (v : E ⟶ N) (u : O ⟶ N)
    (h₁ : (r ≫ f) ≫ i = e ≫ s) (h₂ : c ≫ m ≫ d = v) (h₃ : s ≫ v = u) :
    r ≫ (f ≫ i ≫ c) ≫ m ≫ d = e ≫ u := by
  simp only [Category.assoc]
  rw [← Category.assoc r f,← Category.assoc (r ≫ f) i,h₁,Category.assoc,h₂,h₃]

private abbrev insertion := (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm).hom

private abbrev oldRead (q : ℕ) :=
  witnessRegularOriginalFullAnalyticCoefficient h₀ h₁ hA hdet D hD q

set_option linter.defProp false in
private def namedRegularCoefficient (q : ℕ) :
    (F h₀ h₁ hA hdet D hD).map
      (cartierRegularNumeratorInclusion (Z := Y h₀ h₁ hA hdet D hD)
        (I := T h₀ h₁ hA hdet D hD) (H₀ h₀ h₁ hA hdet D hD hForm)
        (hB h₀ h₁ hA hdet D hD hForm) q) ≫
      ω h₀ h₁ hA hdet D hD hForm q ≫ (P (a h₀ h₁ hA hdet D hD)).map (m q) =
    oldRead h₀ h₁ hA hdet D hD q :=
  witnessRegular_comp_regularAnalyticCoefficient h₀ h₁ hA hdet D hD hForm q

set_option linter.defProp false in
def witnessCompactLog_regularPrecompFour :=
  precompAnalyticCoefficient
    ((insertion h₀ h₁ hA hdet D hD hForm).f 4)
    ((toTwoTerm h₀ h₁ hA hdet D hD hForm).f 4)
    (twoTermPreviousTermIso (d₀ h₀ h₁ hA hdet D hD hForm) 5).hom
    (compactTermToAnalyticLog hd h₀ h₁ hA hdet D hD hForm 4)
    ((witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD).hom.f 4)
    (degreeReadOnCompact h₀ h₁ hA hdet D hD 4) _ _ _ _
    (witnessRegularToCompactLog_previous h₀ h₁ hA hdet D hD hForm)
    (witnessCompactLog_regularAnalyticTerm_read hd h₀ h₁ hA hdet D hD hForm 4)
    (namedRegularCoefficient h₀ h₁ hA hdet D hD hForm 4)

set_option linter.defProp false in
def witnessCompactLog_regularPrecompFive :=
  precompAnalyticCoefficient
    ((insertion h₀ h₁ hA hdet D hD hForm).f 5)
    ((toTwoTerm h₀ h₁ hA hdet D hD hForm).f 5)
    (twoTermLastTermIso (d₀ h₀ h₁ hA hdet D hD hForm) 5).hom
    (compactTermToAnalyticLog hd h₀ h₁ hA hdet D hD hForm 5)
    ((witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD).hom.f 5)
    (degreeReadOnCompact h₀ h₁ hA hdet D hD 5) _ _ _ _
    (witnessRegularToCompactLog_last h₀ h₁ hA hdet D hD hForm)
    (witnessCompactLog_regularAnalyticTerm_read hd h₀ h₁ hA hdet D hD hForm 5)
    (namedRegularCoefficient h₀ h₁ hA hdet D hD hForm 5)

variable (c : R h₀ h₁ hA hdet D hD hForm ⟶ L' h₀ h₁ hA hdet D hD)
  (hFour : witnessCompactLogFourToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm ≫
    (witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD).hom.f 4 = c.hom.f 4)
  (hFive : witnessCompactLogFiveToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm ≫
    (witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD).hom.f 5 = c.hom.f 5)

private abbrev R_isTwoTerm : (R h₀ h₁ hA hdet D hD hForm).obj =
    (twoTerm (d₀ h₀ h₁ hA hdet D hD hForm) 5).obj :=
  congrArg (fun K => (CochainComplex.Plus.ι _).obj K)
    (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm)

private abbrev logOrdinary :=
  (witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD).hom

def witnessCompactLogRegularAnalyticLift :
    R h₀ h₁ hA hdet D hD hForm ⟶ H' hd h₀ h₁ hA hdet D hD := by
  let : ∀ n, Mono ((logOrdinary hd h₀ h₁ hA hdet D hD).f n) :=
    witnessRegularAnalyticLogOrdinaryOnCompact_mono hd h₀ h₁ hA hdet D hD
  exact ⟨presentedTwoTermCochainMapThroughMono _ 5 (R_isTwoTerm h₀ h₁ hA hdet D hD hForm)
    (logOrdinary hd h₀ h₁ hA hdet D hD) c.hom
    (witnessCompactLogFourToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm)
    (witnessCompactLogFiveToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm) hFour hFive⟩

theorem witnessCompactLogRegularAnalyticLift_comp :
    witnessCompactLogRegularAnalyticLift hd h₀ h₁ hA hdet D hD hForm c hFour hFive ≫
      witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD = c := by
  let : ∀ n, Mono ((logOrdinary hd h₀ h₁ hA hdet D hD).f n) :=
    witnessRegularAnalyticLogOrdinaryOnCompact_mono hd h₀ h₁ hA hdet D hD
  apply (CochainComplex.Plus.ι _).map_injective
  exact presentedTwoTermCochainMapThroughMono_comp _ 5 (R_isTwoTerm h₀ h₁ hA hdet D hD hForm)
    (logOrdinary hd h₀ h₁ hA hdet D hD) c.hom
    (witnessCompactLogFourToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm)
    (witnessCompactLogFiveToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm) hFour hFive

private theorem equalAfterNormalizedRead {C : Type*} [Category C]
    {A B D W : C} (r : A ⟶ B) (m n : B ⟶ D) (p : D ⟶ W) [Mono p] {v : A ⟶ W}
    (hm : r ≫ m ≫ p = v) (hn : (r ≫ n) ≫ p = v) :
    r ≫ m = r ≫ n :=
  (cancel_mono p).mp ((Category.assoc r m p).trans (hm.trans hn.symm))

private abbrev c₀ := witnessStrictOrdinaryOriginalFull h₀ h₁ hA hdet D hD hForm

theorem witnessCompactLogRegularAnalyticLift_four :
    witnessCompactLogFourToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm ≫
      (logOrdinary hd h₀ h₁ hA hdet D hD).f 4 = (c₀ h₀ h₁ hA hdet D hD hForm).hom.f 4 := by
  let p := degreeReadOnCompact h₀ h₁ hA hdet D hD 4
  letI : IsIso p := (P (u h₀ h₁ hA hdet D hD)).map_isIso
    (witnessOriginalFullDegreeRead 4).hom
  let r := (insertion h₀ h₁ hA hdet D hD hForm).f 4
  let s := witnessCompactLogFourToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm ≫
    (logOrdinary hd h₀ h₁ hA hdet D hD).f 4
  let t := (c₀ h₀ h₁ hA hdet D hD hForm).hom.f 4
  have h := equalAfterNormalizedRead r s t p
    (witnessCompactLog_regularPrecompFour hd h₀ h₁ hA hdet D hD hForm)
    (witnessStrictOrdinaryOriginalFull_precompFour h₀ h₁ hA hdet D hD hForm)
  exact witnessStrictOriginalAnalyticDegree_ext h₀ h₁ hA hdet D hD hForm 4 h

theorem witnessCompactLogRegularAnalyticLift_five :
    witnessCompactLogFiveToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm ≫
      (logOrdinary hd h₀ h₁ hA hdet D hD).f 5 = (c₀ h₀ h₁ hA hdet D hD hForm).hom.f 5 := by
  let p := degreeReadOnCompact h₀ h₁ hA hdet D hD 5
  letI : IsIso p := (P (u h₀ h₁ hA hdet D hD)).map_isIso
    (witnessOriginalFullDegreeRead 5).hom
  let r := (insertion h₀ h₁ hA hdet D hD hForm).f 5
  let s := witnessCompactLogFiveToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm ≫
    (logOrdinary hd h₀ h₁ hA hdet D hD).f 5
  let t := (c₀ h₀ h₁ hA hdet D hD hForm).hom.f 5
  have h := equalAfterNormalizedRead r s t p
    (witnessCompactLog_regularPrecompFive hd h₀ h₁ hA hdet D hD hForm)
    (witnessStrictOrdinaryOriginalFull_precompFive h₀ h₁ hA hdet D hD hForm)
  exact witnessStrictOriginalAnalyticDegree_ext h₀ h₁ hA hdet D hD hForm 5 h

def witnessCompactLogRegularAnalyticLiftOriginal :
    R h₀ h₁ hA hdet D hD hForm ⟶ H' hd h₀ h₁ hA hdet D hD :=
  witnessCompactLogRegularAnalyticLift hd h₀ h₁ hA hdet D hD hForm (c₀ h₀ h₁ hA hdet D hD hForm)
    (witnessCompactLogRegularAnalyticLift_four hd h₀ h₁ hA hdet D hD hForm)
    (witnessCompactLogRegularAnalyticLift_five hd h₀ h₁ hA hdet D hD hForm)

theorem witnessCompactLogRegularAnalyticLiftOriginal_comp :
    witnessCompactLogRegularAnalyticLiftOriginal hd h₀ h₁ hA hdet D hD hForm ≫
      witnessRegularAnalyticLogOrdinaryOnCompact hd h₀ h₁ hA hdet D hD =
    c₀ h₀ h₁ hA hdet D hD hForm :=
  witnessCompactLogRegularAnalyticLift_comp hd h₀ h₁ hA hdet D hD hForm (c₀ h₀ h₁ hA hdet D hD hForm)
    (witnessCompactLogRegularAnalyticLift_four hd h₀ h₁ hA hdet D hD hForm)
    (witnessCompactLogRegularAnalyticLift_five hd h₀ h₁ hA hdet D hD hForm)

theorem witnessCompactLogRegularAnalyticLiftOriginal_f_four :
    (witnessCompactLogRegularAnalyticLiftOriginal hd h₀ h₁ hA hdet D hD hForm).hom.f 4 =
      witnessCompactLogFourToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm := by
  let g := (logOrdinary hd h₀ h₁ hA hdet D hD).f 4
  letI : Mono g := witnessRegularAnalyticLogOrdinaryOnCompact_mono hd h₀ h₁ hA hdet D hD 4
  apply (cancel_mono g).mp
  have he := congrArg (fun f => f.hom.f (4 : ℤ))
    (witnessCompactLogRegularAnalyticLiftOriginal_comp hd h₀ h₁ hA hdet D hD hForm)
  exact he.trans (witnessCompactLogRegularAnalyticLift_four hd h₀ h₁ hA hdet D hD hForm).symm

theorem witnessCompactLogRegularAnalyticLiftOriginal_f_five :
    (witnessCompactLogRegularAnalyticLiftOriginal hd h₀ h₁ hA hdet D hD hForm).hom.f 5 =
      witnessCompactLogFiveToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm := by
  let g := (logOrdinary hd h₀ h₁ hA hdet D hD).f 5
  letI : Mono g := witnessRegularAnalyticLogOrdinaryOnCompact_mono hd h₀ h₁ hA hdet D hD 5
  apply (cancel_mono g).mp
  have he := congrArg (fun f => f.hom.f (5 : ℤ))
    (witnessCompactLogRegularAnalyticLiftOriginal_comp hd h₀ h₁ hA hdet D hD hForm)
  exact he.trans (witnessCompactLogRegularAnalyticLift_five hd h₀ h₁ hA hdet D hD hForm).symm

theorem witnessCompactLogRegularAnalyticLiftOriginal_residueComp
    {K : CochainComplex.Plus _}
    (ρ : H' hd h₀ h₁ hA hdet D hD ⟶ K)
    (τ : (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).X₃ ⟶ K)
    (h₄ : witnessCompactLogFourToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm ≫ ρ.hom.f 4 =
      ((witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).g ≫ τ).hom.f 4)
    (h₅ : witnessCompactLogFiveToRegularAnalytic hd h₀ h₁ hA hdet D hD hForm ≫ ρ.hom.f 5 =
      ((witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).g ≫ τ).hom.f 5) :
    witnessCompactLogRegularAnalyticLiftOriginal hd h₀ h₁ hA hdet D hD hForm ≫ ρ =
      (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).g ≫ τ := by
  apply (CochainComplex.Plus.ι _).map_injective
  apply presentedTwoTerm_hom_ext (d₀ h₀ h₁ hA hdet D hD hForm) 5 (R_isTwoTerm h₀ h₁ hA hdet D hD hForm)
  · exact
      (congrArg (· ≫ ρ.hom.f 4) (witnessCompactLogRegularAnalyticLiftOriginal_f_four hd h₀ h₁ hA hdet D hD hForm)).trans h₄
  · exact
      (congrArg (· ≫ ρ.hom.f 5) (witnessCompactLogRegularAnalyticLiftOriginal_f_five hd h₀ h₁ hA hdet D hD hForm)).trans h₅

#print axioms witnessRegularAnalyticLogOrdinaryOnCompact
#print axioms witnessRegularAnalyticLogOrdinaryOnCompact_mono
#print axioms witnessCompactLog_regularAnalyticTerm_read
#print axioms witnessCompactLogFourToRegularAnalytic
#print axioms witnessCompactLogFiveToRegularAnalytic
#print axioms witnessCompactLogRegularAnalyticLift_comp
#print axioms witnessCompactLog_regularPrecompFour
#print axioms witnessCompactLog_regularPrecompFive
#print axioms witnessCompactLogRegularAnalyticLiftOriginal_comp
#print axioms witnessCompactLogRegularAnalyticLiftOriginal_residueComp

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
