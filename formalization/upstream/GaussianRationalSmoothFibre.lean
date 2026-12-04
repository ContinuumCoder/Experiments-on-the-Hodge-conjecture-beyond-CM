import MumfordUpstream.GaussianTateHilbertMultisections
import MumfordUpstream.GaussianQuotientRationalConnectivity
import Mumford.PrincipalCurveOpenShrink

/-! Smooth rationally connected fourfold models of the actual fibres
and their presentation for the relative surface Hilbert schemes. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev B := compactPeriodParameterLine

/-- The dimension formula for the smooth integral fibre of a dominant
morphism from a projective variety to a smooth curve. -/
def DimensionOfDominantSmoothProjectiveCurveFibre : Prop :=
  ∀ (X : Variety) (f : X.toOver ⟶ B) (_ : IsDominant f.left)
    (s : schemeComplexPoints B) (F : Variety) (_ : F.toOver ≅ actualComplexFibre f s),
    F.complexDimension + 1 = X.complexDimension

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

private abbrev F (c : ℂ) := complexProjectiveFibre Y.parameter (finiteParameterPoint c)
private abbrev T (c : ℂ) := actualComplexFibre (Y.openChart ≫ Y.parameter) (finiteParameterPoint c)

theorem exists_gaussianRationalSmoothFibres
    (fano : SmoothQuarticDoubleSolidModel) (ghs : RationalConnectivityFromAffineGeneralFibres)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (smoothReduced : SmoothComplexSchemeIsReduced)
    (dim : DimensionOfDominantSmoothProjectiveCurveFibre) (hp : Function.Injective p) (hW : Y.W.complexDimension = 5)
    (g : ℂ[X]) (hg : g ≠ 0) :
    ∃ (d : ℂ[X]), d ≠ 0 ∧ g ∣ d ∧ ∀ c : ℂ, d.eval c ≠ 0 → Nonempty (GaussianSmoothFibre Y c) := by
  obtain ⟨Z,hZ,hSm⟩ := gaussianCofinite_fibre_smooth Y smooth
  obtain ⟨D,hD,hI⟩ := gaussianCofinite_fibre_isIntegral_of_smooth Y density smoothReduced
  let Z' := insert 0 (Z ∪ D)
  obtain ⟨d,hd,hgd,hD'⟩ := Mumford.exists_principalOpen_shrink_finite g hg Z' ((hZ.union hD).insert 0)
  refine ⟨d,hd,hgd,fun c hc => ?_⟩
  have hx := ((hD' c).mp hc).2
  have hn : c ≠ 0 := fun he => hx (Or.inl he)
  have hs := hSm c (fun h => hx (Or.inr (Or.inl h)))
  have hi := hI c (fun h => hx (Or.inr (Or.inr h))) hs
  let : IsSeparated B.hom := inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let W := complexProjectiveFibre_variety Y.parameter (finiteParameterPoint c) hs hi
  let v : T Y c ⟶ W.toOver := complexFibreMap Y.parameter (finiteParameterPoint c) Y.openChart
  have hv : IsOpenImmersion v.left := complexFibreMap_isOpenImmersion Y.parameter (finiteParameterPoint c) Y.openChart Y.chartOpen
  let : IsIntegral (T Y c).left := gaussianFibreOpen_isIntegral Y c hn
  have hOpen : CommonNonemptyOpen W.toOver (T Y c) := ⟨T Y c,inferInstance,v,𝟙 _,hv,inferInstance⟩
  have hRC := gaussianActualNonzeroFibre_model_rationallyConnected Y fano ghs hp c hn W hOpen
  have hDim := dim Y.W Y.parameter (gaussianCompactParameter_isDominant Y) (finiteParameterPoint c) W (Iso.refl _)
  rw [hW] at hDim
  exact ⟨⟨W,Iso.refl _,Category.id_comp _,by omega,hRC⟩⟩

#print axioms exists_gaussianRationalSmoothFibres

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
