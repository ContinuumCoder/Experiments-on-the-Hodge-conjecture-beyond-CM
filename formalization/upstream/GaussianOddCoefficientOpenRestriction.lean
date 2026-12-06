import MumfordUpstream.GaussianPrincipalProductChartRestriction
import MumfordUpstream.RationalHigherDirectImageCartesian
import MumfordUpstream.RationalOpenSheafificationUnit
import MumfordUpstream.CurveDirectImageBettiSheaf
import MumfordUpstream.FiberLocalSystem
import Mumford.LocalSystemKernel

/-! The actual Gaussian coefficient sheaves and their transition along
divisibility of the defining principal-open polynomials. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology TopCat.Presheaf
open Mumford.Cubic Mumford.CurveFiberStalk Mumford.DeligneIntersectionComplex
open Mumford.CurveDerivedPushforward
open Mumford.FiberLocalSystem Mumford.LocalSystemKernel Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveMarkedOpenLeray MumfordUpstream.CurveDirectImageBettiSheaf
open MumfordUpstream.RationalOpenSheafification MumfordUpstream.RationalBettiCartesianOpen
open MumfordUpstream.RationalHigherDirectImageCartesian MumfordUpstream.RationalBettiOpenSquare
open MumfordUpstream.ExactDerivedImageTransport
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Polynomial

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev R := ModuleCat.{0} ℚ
private abbrev J (S : TopCat.{0}) := Opens.grothendieckTopology S
private abbrev sh (S : TopCat.{0}) := presheafToSheaf (J S) R
private abbrev C (S : TopCat.{0}) := RationalSheaves S

local instance gaussianOddRestrictionSheafify (S : TopCat.{0}) : HasSheafify (J S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance gaussianOddRestrictionDerived (S : TopCat.{0}) : HasDerivedCategory (C S) :=
  HasDerivedCategory.standard _

private abbrev H (S : TopCat.{0}) (n : ℕ) := DerivedCategory.Plus.homologyFunctor (C S) (n : ℤ)

private theorem normalizeSourceTransport
    {X U S : TopCat.{0}} (i : U ⟶ X) (f : X ⟶ S) {k : U ⟶ S} (h : i ≫ f = k)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace U] [StronglyLocallyContractibleSpace U] [MetrizableSpace U]
    (IX : InjectiveResolution (constantRationalSheaf X)) (IU : InjectiveResolution (constantRationalSheaf U))
    (n : ℕ)
    (hNorm : (H S n).map (sourceRestriction i f) ≫ (directImageBettiSheafIso (i ≫ f) IU n).hom =
      (directImageBettiSheafIso f IX n).hom ≫ (sh S).map (bettiSourceRestriction i f n)) :
    (H S n).map (sourceRestriction i f ≫ eqToHom (congrArg directImageConstant h)) ≫
      (directImageBettiSheafIso k IU n).hom =
    (directImageBettiSheafIso f IX n).hom ≫ (sh S).map (bettiFamilyMap i f k h n) := by
  subst k
  simpa only [bettiFamilyMap_eq_sourceRestriction,eqToHom_refl,Category.comp_id] using hNorm

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]} (h : d ∣ g)

private abbrev Bbase := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev B (c : ℂ[X]) := (Opens.toTopCat Bbase).obj (gaussianPrincipalAnalyticParameter c)
private abbrev X (c : ℂ[X]) := gaussianPrincipalTotalSpace Y c
private abbrev U (c : ℂ[X]) := (Opens.toTopCat (X Y c)).obj (gaussianPrincipalMarkedOpen Y c)
private abbrev f (c : ℂ[X]) := gaussianPrincipalRestrictedMap Y c
private abbrev i (c : ℂ[X]) := gaussianPrincipalMarkedInclusion Y c
private abbrev s (c : ℂ[X]) := gaussianPrincipalRestrictedSign Y c
private abbrev a := gaussianPrincipalTotalInclusionOfDvd Y h
private abbrev z := gaussianPrincipalMarkedInclusionOfDvd Y h
private abbrev b := gaussianPrincipalParameterInclusionOfDvd h

theorem gaussianPrincipalMarkedInclusionOfDvd_naturality :
    z Y h ≫ i Y d = i Y g ≫ a Y h := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem gaussianPrincipalRestrictedSign_naturality :
    a Y h ≫ s Y d = s Y g ≫ a Y h := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

private abbrev sign (c : ℂ[X]) :=
  sourceOverEndomorphism (f Y c) (s Y c) (gaussianPrincipalRestrictedSign_over Y c)
private abbrev res (c : ℂ[X]) := sourceRestriction (i Y c) (f Y c)

abbrev gaussianOddCoefficientImage (c : ℂ[X]) :=
  image ((H (B c) 4).map ((𝟙 _ - sign Y c) ≫ res Y c))

private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev embedX (c : ℂ[X]) := (gaussianPrincipalTotalOpen Y c).isOpenEmbedding
private abbrev embedU (c : ℂ[X]) :=
  (embedX Y c).comp (gaussianPrincipalMarkedOpen Y c).isOpenEmbedding

local instance gaussianOddAmbientLocalContractibility : StronglyLocallyContractibleSpace (W Y) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace

local instance gaussianOddAmbientMetrizable : MetrizableSpace (W Y) :=
  inferInstanceAs (MetrizableSpace Y.W.analyticSpace)

local instance gaussianOddCompactLocalContractibility (c : ℂ[X]) : StronglyLocallyContractibleSpace (X Y c) :=
  (embedX Y c).stronglyLocallyContractibleSpace

local instance gaussianOddCompactMetrizable (c : ℂ[X]) : MetrizableSpace (X Y c) :=
  (embedX Y c).isEmbedding.metrizableSpace

local instance gaussianOddMarkedLocalContractibility (c : ℂ[X]) : StronglyLocallyContractibleSpace (U Y c) :=
  (embedU Y c).stronglyLocallyContractibleSpace

local instance gaussianOddMarkedMetrizable (c : ℂ[X]) : MetrizableSpace (U Y c) :=
  (embedU Y c).isEmbedding.metrizableSpace

local instance gaussianOddMarkedLocallyPathConnected (c : ℂ[X]) : LocallyPathConnectedSpace (U Y c) := by
  let : StronglyLocallyContractibleSpace (U Y c) := gaussianOddMarkedLocalContractibility Y c
  infer_instance

private abbrev IX (c : ℂ[X]) := injectiveResolution (constantRationalSheaf (X Y c))
private abbrev IU (c : ℂ[X]) := injectiveResolution (constantRationalSheaf (U Y c))

private abbrev hs (c : ℂ[X]) := gaussianPrincipalRestrictedSign_over Y c
private abbrev hb := gaussianPrincipalParameterInclusionOfDvd_isOpenEmbedding h
private abbrev ha := (gaussianPrincipalTotalInclusionOfDvd_isOpenEmbedding Y h).isEmbedding
private abbrev hz := (gaussianPrincipalMarkedInclusionOfDvd_isOpenEmbedding Y h).isEmbedding
private abbrev cf := gaussianPrincipalTotalInclusionOfDvd_square Y h
private abbrev ck := gaussianPrincipalMarkedInclusionOfDvd_square Y h
private abbrev ra := gaussianPrincipalTotalInclusionOfDvd_range Y h
private abbrev rz := gaussianPrincipalMarkedInclusionOfDvd_range Y h
private abbrev e := higherDirectImageCartesianIso (IX Y d) (IX Y g) (a Y h) (hb h) (cf Y h) (ha Y h) (ra Y h) 4
private abbrev u := higherDirectImageCartesianIso (IU Y d) (IU Y g) (z Y h) (hb h) (ck Y h) (hz Y h) (rz Y h) 4

/-- The compact fourth direct image restricts along the actual inclusion
of principal parameter opens. -/
abbrev gaussianCompactFourOpenRestrictionIso := e Y h

private abbrev SignNormalization (c : ℂ[X]) :=
  (H (B c) 4).map (sign Y c) ≫ (directImageBettiSheafIso (f Y c) (IX Y c) 4).hom =
    (directImageBettiSheafIso (f Y c) (IX Y c) 4).hom ≫
      (sh (B c)).map (bettiFamilyMap (s Y c) (f Y c) (f Y c) (hs Y c) 4)

private abbrev MarkedNormalization (c : ℂ[X]) :=
  (H (B c) 4).map (res Y c) ≫ (directImageBettiSheafIso (i Y c ≫ f Y c) (IU Y c) 4).hom =
    (directImageBettiSheafIso (f Y c) (IX Y c) 4).hom ≫
      (sh (B c)).map (bettiFamilyMap (i Y c) (f Y c) (i Y c ≫ f Y c) rfl 4)

private theorem sign_square_on_four (n₀ : SignNormalization Y d) (n₁ : SignNormalization Y g) :
    (rationalOpenPullback (hb h)).map ((H (B d) 4).map (sign Y d)) ≫ (e Y h).hom =
      (e Y h).hom ≫ (H (B g) 4).map (sign Y g) :=
  higherDirectImageCartesianIso_naturality (IX Y d) (IX Y g) (IX Y d) (IX Y g)
    (a Y h) (a Y h) (s Y d) (s Y g) (hb h) (cf Y h) (cf Y h) (hs Y d) (hs Y g)
    (gaussianPrincipalRestrictedSign_naturality Y h) (ha Y h) (ha Y h) (ra Y h) (ra Y h)
    4 (sign Y d) (sign Y g) n₀ n₁

private theorem restriction_square_on_four (n₀ : MarkedNormalization Y d) (n₁ : MarkedNormalization Y g) :
    (rationalOpenPullback (hb h)).map ((H (B d) 4).map (res Y d)) ≫ (u Y h).hom =
      (e Y h).hom ≫ (H (B g) 4).map (res Y g) :=
  higherDirectImageCartesianIso_naturality (IX Y d) (IX Y g) (IU Y d) (IU Y g)
    (a Y h) (z Y h) (i Y d) (i Y g) (hb h) (cf Y h) (ck Y h) rfl rfl
    (gaussianPrincipalMarkedInclusionOfDvd_naturality Y h) (ha Y h) (hz Y h) (ra Y h) (rz Y h)
    4 (res Y d) (res Y g) n₀ n₁

private abbrev oddMap (c : ℂ[X]) := (H (B c) 4).map ((𝟙 _ - sign Y c) ≫ res Y c)

/-- The actual odd coefficient image has locally constant germs on
every principal open carrying the two product-chart bases. -/
theorem gaussianOddCoefficient_hasLocalGermBasis (c : ℂ[X]) [LocallyConnectedSpace (B c)]
    (hX : ContractibleProductChartBasis (f Y c))
    (hU : ContractibleProductChartBasis (i Y c ≫ f Y c)) :
    HasLocalGermBasis (gaussianOddCoefficientImage Y c) :=
  image_hasLocalGermBasis (oddMap Y c)
    (directImage_hasLocalGermBasis (f Y c) (IX Y c) 4 hX)
    (directImage_hasLocalGermBasis (i Y c ≫ f Y c) (IU Y c) 4 hU)

private theorem oddMap_square
    (sd : SignNormalization Y d) (sg : SignNormalization Y g)
    (id : MarkedNormalization Y d) (ig : MarkedNormalization Y g) :
    (rationalOpenPullback (hb h)).map (oddMap Y d) ≫ (u Y h).hom =
      (e Y h).hom ≫ oddMap Y g := by
  have hf (c : ℂ[X]) : (H (B c) 4).map ((𝟙 _ - sign Y c) ≫ res Y c) =
      (𝟙 _ - (H (B c) 4).map (sign Y c)) ≫ (H (B c) 4).map (res Y c) := by
    rw [Functor.map_comp,Functor.map_sub,(H (B c) 4).map_id]
  change (rationalOpenPullback (hb h)).map ((H (B d) 4).map ((𝟙 _ - sign Y d) ≫ res Y d)) ≫
      (u Y h).hom = (e Y h).hom ≫ (H (B g) 4).map ((𝟙 _ - sign Y g) ≫ res Y g)
  rw [hf d,hf g]
  exact oddImageRestriction_square (rationalOpenPullback (hb h)) _ _ _ _ (e Y h) (u Y h)
    (sign_square_on_four Y h sd sg) (restriction_square_on_four Y h id ig)

def gaussianOddCoefficientOpenRestrictionIso_of_normalization
    (sd : SignNormalization Y d) (sg : SignNormalization Y g)
    (id : MarkedNormalization Y d) (ig : MarkedNormalization Y g) :
    (rationalOpenPullback (hb h)).obj (gaussianOddCoefficientImage Y d) ≅ gaussianOddCoefficientImage Y g :=
  exactImageIso (rationalOpenPullback (hb h)) (e Y h) (u Y h) (oddMap_square Y h sd sg id ig)

theorem gaussianOddCoefficientOpenRestrictionIso_factor_of_normalization
    (sd : SignNormalization Y d) (sg : SignNormalization Y g)
    (id : MarkedNormalization Y d) (ig : MarkedNormalization Y g) :
    (rationalOpenPullback (hb h)).map (factorThruImage (oddMap Y d)) ≫
      (gaussianOddCoefficientOpenRestrictionIso_of_normalization Y h sd sg id ig).hom =
    (e Y h).hom ≫ factorThruImage (oddMap Y g) :=
  exactImageIso_factor (rationalOpenPullback (hb h)) (e Y h) (u Y h) _

private theorem signNormalization (c : ℂ[X]) : SignNormalization Y c :=
  normalizeSourceTransport (s Y c) (f Y c) (hs Y c) (IX Y c) (IX Y c) 4
    (sourceRestriction_BettiSheaf (s Y c) (f Y c) (IX Y c) (IX Y c) 4 _ (fun _ => rfl))

private theorem markedNormalization (c : ℂ[X]) : MarkedNormalization Y c := by
  change (H (B c) 4).map (res Y c) ≫ (directImageBettiSheafIso (i Y c ≫ f Y c) (IU Y c) 4).hom =
    (directImageBettiSheafIso (f Y c) (IX Y c) 4).hom ≫
      (sh (B c)).map (bettiFamilyMap (i Y c) (f Y c) (i Y c ≫ f Y c) rfl 4)
  rw [bettiFamilyMap_eq_sourceRestriction,eqToHom_refl,Category.comp_id]
  exact sourceRestriction_BettiSheaf (i Y c) (f Y c) (IX Y c) (IU Y c) 4 _ (fun _ => rfl)

/-- The coefficient image on a smaller principal parameter open is the
restriction of the actual degree-four odd coefficient image. -/
def gaussianOddCoefficientOpenRestrictionIso :
    (rationalOpenPullback (hb h)).obj (gaussianOddCoefficientImage Y d) ≅ gaussianOddCoefficientImage Y g :=
  gaussianOddCoefficientOpenRestrictionIso_of_normalization Y h (signNormalization Y d) (signNormalization Y g)
    (markedNormalization Y d) (markedNormalization Y g)

theorem gaussianOddCoefficientOpenRestrictionIso_factor :
    (rationalOpenPullback (hb h)).map (sourceRestrictionImageQuotient (i Y d) (f Y d) (𝟙 _ - sign Y d)) ≫
      (gaussianOddCoefficientOpenRestrictionIso Y h).hom =
    (e Y h).hom ≫ sourceRestrictionImageQuotient (i Y g) (f Y g) (𝟙 _ - sign Y g) :=
  gaussianOddCoefficientOpenRestrictionIso_factor_of_normalization Y h (signNormalization Y d) (signNormalization Y g)
    (markedNormalization Y d) (markedNormalization Y g)

/-- The actual coefficient stalk at a point of the smaller parameter open
is identified with its stalk on the original parameter open. -/
def gaussianOddCoefficientStalkIso (x : B g) :
    (stalkFunctor R (b h x)).obj (gaussianOddCoefficientImage Y d).obj ≅
      (stalkFunctor R x).obj (gaussianOddCoefficientImage Y g).obj :=
  rationalOpenPullbackStalkIso (hb h) (gaussianOddCoefficientImage Y d) x ≪≫
    (stalkFunctor R x).mapIso
      ((sheafToPresheaf (J (B g)) R).mapIso (gaussianOddCoefficientOpenRestrictionIso Y h))

/-- The native compact degree-four stalk comparison under divisibility. -/
def gaussianCompactFourStalkIso (x : B g) :
    directImageStalk (f Y d) 4 (b h x) ≅ directImageStalk (f Y g) 4 x :=
  rationalOpenPullbackStalkIso (hb h) ((H (B d) 4).obj (directImageConstant (f Y d))) x ≪≫
    ((sheafToPresheaf (J (B g)) R) ⋙ stalkFunctor R x).mapIso (e Y h)

/-- At each stalk, the native degree-four comparison commutes with the
actual odd-restriction quotient. -/
theorem gaussianOddCoefficientStalkIso_factor (x : B g) :
    ((sheafToPresheaf (J (B d)) R) ⋙ stalkFunctor R (b h x)).map
      (sourceRestrictionImageQuotient (i Y d) (f Y d) (𝟙 _ - sign Y d)) ≫
        (gaussianOddCoefficientStalkIso Y h x).hom =
    (gaussianCompactFourStalkIso Y h x).hom ≫
      ((sheafToPresheaf (J (B g)) R) ⋙ stalkFunctor R x).map
        (sourceRestrictionImageQuotient (i Y g) (f Y g) (𝟙 _ - sign Y g)) := by
  let a := (H (B d) 4).obj (directImageConstant (f Y d))
  let l := gaussianOddCoefficientImage Y d
  let q := sourceRestrictionImageQuotient (i Y d) (f Y d) (𝟙 _ - sign Y d)
  let q' := sourceRestrictionImageQuotient (i Y g) (f Y g) (𝟙 _ - sign Y g)
  let E := gaussianOddCoefficientOpenRestrictionIso Y h
  let L := rationalOpenPullback (hb h)
  let S := (sheafToPresheaf (J (B d)) R) ⋙ stalkFunctor R (b h x)
  let S' := (sheafToPresheaf (J (B g)) R) ⋙ stalkFunctor R x
  let t := rationalOpenPullbackStalkIso (hb h) a x
  let u := rationalOpenPullbackStalkIso (hb h) l x
  have hn : S.map q ≫ u.hom = t.hom ≫ S'.map (L.map q) :=
    rationalOpenPullbackStalkIso_naturality (hb h) q x
  change S.map q ≫ u.hom ≫ S'.map E.hom = (t.hom ≫ S'.map (e Y h).hom) ≫ S'.map q'
  rw [reassoc_of% hn, Category.assoc, ← S'.map_comp, gaussianOddCoefficientOpenRestrictionIso_factor Y h,
    S'.map_comp]

#print axioms gaussianOddCoefficientOpenRestrictionIso_of_normalization
#print axioms gaussianOddCoefficientOpenRestrictionIso
#print axioms gaussianOddCoefficientOpenRestrictionIso_factor
#print axioms gaussianOddCoefficientStalkIso
#print axioms gaussianOddCoefficientStalkIso_factor
#print axioms gaussianOddCoefficient_hasLocalGermBasis

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
