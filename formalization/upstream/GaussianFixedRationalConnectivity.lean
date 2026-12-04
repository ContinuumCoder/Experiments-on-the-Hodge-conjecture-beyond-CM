import MumfordUpstream.GaussianFixedQuarticFibre
import MumfordUpstream.ProjectiveRationalConnectedness
import MumfordUpstream.ProjectiveFibreInvolution

/-! Rational connectedness of a projective model of each nonzero
Gaussian fibre, through the actual quartic pencil. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.DoubleSolid
open Mumford.PolynomialParameter Mumford.QuadraticCover MvPolynomial
open MumfordUpstream.GaussianCompactCubicChart MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev A := MvPolynomial (Fin 3) ℂ
private abbrev R := GaussianFixedNormalizedRing

/-- The canonical bundle formula, Campana and Kollár–Miyaoka–Mori for a
smooth quartic double solid and any nonempty affine principal chart of it.
The linear reparametrization affects only the choice of affine chart. -/
def SmoothQuarticDoubleSolidModel : Prop :=
  ∀ (F : MvPolynomial (Fin 4) ℂ) (_ : F.IsHomogeneous 4) (a : ℂ) (_ : a ≠ 0)
    (_ : ∀ i, Algebra.Smooth ℂ (HypersurfaceAlgebra (chartEquation i F a)))
    (v : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) (d : A) (_ : d ≠ 0),
    IsIntegral (Spec (.of (LocalizedRootAlgebra (C a * quarticOnMonicChart v F) d))) ∧
    ∃ X : Variety, RationallyConnected X ∧
      CommonNonemptyOpen X.toOver (affineSchemeOver ℂ (LocalizedRootAlgebra (C a * quarticOnMonicChart v F) d))

/-- Graber–Harris–Starr after closing the graph of a dominant map to the
projective line and resolving it. The good affine fibres must each have
a dense open in common with a smooth rationally connected model. -/
def RationalConnectivityFromAffineGeneralFibres : Prop :=
  ∀ {U : CS} (f : U ⟶ compactPeriodParameterLine) (_ : IsDominant f.left)
    (_ : IsIntegral U.left) (_ : IsAffine U.left) (_ : LocallyOfFiniteType U.hom),
    (∃ bad : Set ℂ, bad.Finite ∧ ∀ s ∉ bad,
      IsIntegral (actualComplexFibre f (finiteParameterPoint s)).left ∧
      ∃ X : Variety, RationallyConnected X ∧ CommonNonemptyOpen X.toOver (actualComplexFibre f (finiteParameterPoint s))) →
    ∀ W : Variety, CommonNonemptyOpen W.toOver U → RationallyConnected W

def affineIsoOfAlgEquiv {S T : Type} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    (e : S ≃ₐ[ℂ] T) : affineSchemeOver ℂ S ≅ affineSchemeOver ℂ T := by
  let i := affineAlgHomOverSpecEquiv ℂ T S e.symm.toAlgHom
  let : IsIso ((Over.forget _).map i) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op).hom)
  letI : IsIso i := isIso_of_reflects_iso i (Over.forget _)
  exact asIso i

theorem commonNonemptyOpen_compIso {X Y Z : CS} (e : Y ≅ Z) :
    CommonNonemptyOpen X Y → CommonNonemptyOpen X Z := by
  rintro ⟨T,hT,a,b,ha,hb⟩
  let : IsOpenImmersion b.left := hb
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  exact ⟨T,hT,a,b ≫ e.hom,ha,inferInstanceAs (IsOpenImmersion (b.left ≫ e.hom.left))⟩

private def quarticFibreSpecIso (p : IncidenceIndex → ℂ) (c s : ℂ) :
    affineSchemeOver ℂ (FibreRing (gaussianFixedEllipticCoordinate p c) s) ≅
      actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s) := by
  let u := gaussianFixedEllipticCoordinate p c
  let j := finiteParameterChartOver.left
  let : IsOpenImmersion j := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  have h := pullback_comp_mono (specialization_isPullback u s) j
  let h' : IsPullback (Spec.map (CommRingCat.ofHom (specialization u s).toRingHom))
      (affineSchemeOver ℂ (FibreRing u s)).hom (gaussianFixedEllipticParameter p c).left
      (finiteParameterPoint s).left := h
  exact Over.isoMk h'.isoPullback h'.isoPullback_hom_snd

/-- All but finitely many second-parameter fibres carry the literal
smooth double-solid chart, and they therefore have rationally connected
projective models. This works at every nonzero original parameter. -/
theorem gaussianFixedQuarticCofinite_rationalModels (fano : SmoothQuarticDoubleSolidModel)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ s ∉ bad,
      IsIntegral (actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s)).left ∧
      ∃ X : Variety, RationallyConnected X ∧
        CommonNonemptyOpen X.toOver (actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s)) := by
  obtain ⟨bad,hBad,hOutside⟩ := fixedCover_cofinite_allCharts_smooth p hp 2 hc
  refine ⟨bad,hBad,fun s hs => ?_⟩
  obtain ⟨hs₀,hs₁,hSm⟩ := hOutside s hs
  have hScale := mul_ne_zero (mul_ne_zero hc hs₀) (sub_ne_zero.mpr hs₁)
  obtain ⟨hI,X,hRC,hOpen⟩ := fano (branchQuarticPencil p (c^2*s) (s-1))
    (branchQuartic_isHomogeneous p (c^2*s) (s-1)) (c*s*(s-1)) hScale (hSm _ hScale)
    (cubicIncidenceLinearEquiv p hp) (gaussianFixedQuarticDenominator p s)
    (gaussianFixedQuarticDenominator_ne_zero p s hs₀ hs₁)
  let e := (affineIsoOfAlgEquiv (gaussianFixedQuarticFibreEquiv p hp c s).symm).trans (quarticFibreSpecIso p c s)
  let S := LocalizedRootAlgebra (C (c*s*(s-1)) * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp)
    (branchQuarticPencil p (c^2*s) (s-1))) (gaussianFixedQuarticDenominator p s)
  letI : IsIntegral (Spec (.of S)) := hI
  letI : IsIntegral (affineSchemeOver ℂ S).left := hI
  letI : IsIntegral ((Over.forget _).obj (affineSchemeOver ℂ S)) := hI
  let E := (Over.forget _).mapIso e
  let : Nonempty ((actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s)).left) :=
    ⟨E.hom (genericPoint (Spec (.of S)))⟩
  exact ⟨isIntegral_of_isOpenImmersion E.inv,X,hRC,commonNonemptyOpen_compIso e hOpen⟩

/-- A smooth projective model of the marked Gaussian fibre is rationally
connected at every nonzero parameter. -/
theorem gaussianFixedModel_rationallyConnected (fano : SmoothQuarticDoubleSolidModel)
    (ghs : RationalConnectivityFromAffineGeneralFibres)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0)
    (hFT : LocallyOfFiniteType (affineSchemeOver ℂ (R p c)).hom)
    (W : Variety) (hOpen : CommonNonemptyOpen W.toOver (affineSchemeOver ℂ (R p c))) :
    RationallyConnected W := by
  let : IsDomain (R p c) := gaussianFixedNormalizedRing_isDomain p c hc
  exact ghs (gaussianFixedEllipticParameter p c) (gaussianFixedEllipticParameter_isDominant p c hc)
    (inferInstanceAs (IsIntegral (Spec (.of (R p c))))) (inferInstanceAs (IsAffine (Spec (.of (R p c)))))
    hFT (gaussianFixedQuarticCofinite_rationalModels fano p hp c hc) W hOpen

#print axioms gaussianFixedQuarticCofinite_rationalModels
#print axioms gaussianFixedModel_rationallyConnected

end
end MumfordUpstream.GaussianWeierstrassScheme
