import MumfordUpstream.GaussianAnalyticCompactFibre
import MumfordUpstream.CurveSmoothLerayEdge
import MumfordUpstream.ProjectiveCurveSNCProductCharts
import MumfordUpstream.RationalOrdinaryBettiPullback
import MumfordUpstream.RationalBettiOpenRestriction

/-! Degree-five Leray correction for the original compact Gaussian
family, with the actual geometric sign and geometric fibre restriction. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace
open Mumford.Cubic Mumford.Betti Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.CurveDerivedPushforward Mumford.AffinePunctureCover Mumford.PuncturedPlaneLocalSystem
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveSmoothLerayEdge
open MumfordUpstream.RationalOrdinaryBettiPullback MumfordUpstream.RationalBettiOpenRestriction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev Q := ModuleCat.of ℚ ℚ
local instance gaussianCompactLerayNaturalityDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance gaussianCompactLerayNaturalityModuleDerived : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])

private abbrev B := compactPeriodParameterLine
private abbrev Btop := schemeComplexPointsFunctor.obj B
private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev V := gaussianPrincipalAnalyticParameter g
private abbrev T := gaussianPrincipalTotalOpen Y g
private abbrev S := gaussianPrincipalTotalSpace Y g
private abbrev f := gaussianAnalyticParameter Y
private abbrev f₀ := gaussianPrincipalRestrictedMap Y g
private abbrev d := gaussianPrincipalRestrictedSign Y g
private abbrev hd := gaussianPrincipalRestrictedSign_isOpenEmbedding Y g
private abbrev ρ := restrictCohomology (T Y g).inclusion' (T Y g).isOpenEmbedding 5
private abbrev pull := @Functor.singularCohomologyPullback ℚ _ Q

variable [LocallyPathConnectedSpace (W Y)] [StronglyLocallyContractibleSpace (W Y)]
  [MetrizableSpace (W Y)] (J : InjectiveResolution (constantRationalSheaf (W Y)))
  [LocallyPathConnectedSpace (S Y g)] [StronglyLocallyContractibleSpace (S Y g)]
  [MetrizableSpace (S Y g)] (I : InjectiveResolution (constantRationalSheaf (S Y g)))

private abbrev α := (compactBettiSheafIso J 5).hom

/-- The regular total-space restriction in the Leray correction agrees
with singular restriction through the canonical comparisons. -/
theorem gaussianPrincipal_restrictBetti :
    α Y J ≫ ρ Y g = pull (T Y g).inclusion' 5 ≫ (totalBettiSheafIso (f₀ Y g) I 5).hom := by
  have hα : α Y J = (totalBettiSheafIso (f Y) J 5).hom :=
    compactBettiSheafIso_eq_totalBettiSheafIso J (f Y) 5
  rw [hα]
  exact totalBettiSheafIso_pullback (T Y g).inclusion' I J (f Y) (f₀ Y g) (T Y g).isOpenEmbedding 5

include I in
/-- The involution on the principal-open sheaf cohomology is the
restriction of the genuine algebraic involution on compact Betti cohomology. -/
theorem gaussianPrincipal_restrictSignBetti (x : Y.W.rationalCohomology 5) :
    restrictCohomology (d Y g) (hd Y g) 5 (ρ Y g (α Y J x)) =
      ρ Y g (α Y J (pullback Y.sign 5 x)) := by
  let j := (T Y g).inclusion'
  let c := (totalBettiSheafIso (f₀ Y g) I 5).hom
  let R := restrictCohomology (d Y g) (hd Y g) 5
  have hr : α Y J ≫ ρ Y g = pull j 5 ≫ c := gaussianPrincipal_restrictBetti Y g J I
  have hd' : c ≫ R = pull (d Y g) 5 ≫ c :=
    totalBettiSheafIso_pullback (d Y g) I I (f₀ Y g) (f₀ Y g) (hd Y g) 5
  have hcomp : (pull j 5 ≫ c) ≫ R = pull (gaussianAnalyticSign Y) 5 ≫ pull j 5 ≫ c := by
    rw [Category.assoc,hd',← Category.assoc,← Functor.singularCohomologyPullback_comp,
      gaussianPrincipalRestrictedSign_comm,Functor.singularCohomologyPullback_comp,Category.assoc]
  have h := ConcreteCategory.congr_hom hcomp x
  change R ((pull j 5 ≫ c) x) = (pull j 5 ≫ c) (pullback Y.sign 5 x) at h
  rw [← hr] at h
  exact h

include I in
/-- Vanishing on the original smooth projective scheme fibre implies
vanishing under the degree-five Leray edge on the principal open. -/
theorem gaussianPrincipal_lerayEdge_zero_of_fibre_zero
    (hg : g ≠ 0) (hchart : ContractibleProductChartBasis (f₀ Y g))
    (s : schemeComplexPoints B)
    (hs : schemeComplexPoints.underlying s ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (F : Variety) (e : F.toOver ≅ actualComplexFibre Y.parameter s)
    (x : Y.W.rationalCohomology 5)
    (hx : pullback (e.hom ≫ complexFibreProjection Y.parameter s) 5 x = 0) :
    lerayEdge (f₀ Y g) 5 (ρ Y g (α Y J x)) = 0 := by
  let s₀ : TopCat.of (V g) := ⟨s,nativeFibreParameter_mem_principal g s hs⟩
  let e₀ : TopCat.of F.analyticSpace ≅ fiberSpace (f₀ Y g) s₀ :=
    TopCat.isoOfHomeo (gaussianCompactFibreHomeomorph Y g s hs F e)
  let j := (T Y g).inclusion'
  let k := fiberInclusion (f₀ Y g) s₀
  let a := pull e₀.hom 5
  have h : e₀.hom ≫ k ≫ j = pointsMap (e.hom ≫ complexFibreProjection Y.parameter s) :=
    gaussianCompactFibreHomeomorph_inclusion Y g s hs F e
  have hR : pull (pointsMap (e.hom ≫ complexFibreProjection Y.parameter s)) 5 =
      pull j 5 ≫ pull k 5 ≫ a := by
    calc
      _ = pull (e₀.hom ≫ k ≫ j) 5 := congrArg (fun z => pull z 5) h.symm
      _ = pull (k ≫ j) 5 ≫ a := Functor.singularCohomologyPullback_comp Q e₀.hom (k ≫ j) 5
      _ = _ := (congrArg (· ≫ a) (Functor.singularCohomologyPullback_comp Q k j 5)).trans (Category.assoc _ _ _)
  have hz : a (pull k 5 (pull j 5 x)) = 0 := (ConcreteCategory.congr_hom hR x).symm.trans hx
  let : IsIso a := inferInstanceAs (IsIso ((Functor.singularCohomologyFunctor Q 5).map e₀.hom.op))
  have h0 : pull k 5 (pull j 5 x) = 0 :=
    (ConcreteCategory.bijective_of_isIso a).1 (hz.trans (map_zero a.hom).symm)
  let : Finite {z : ℂ // g.eval z = 0} := finite_gaussianPrincipalParameterExcluded g hg
  obtain ⟨P,⟨b⟩⟩ := exists_gaussianPrincipalAnalyticPuncturedPlane g hg
  let : PathConnectedSpace (puncturedPlane P) := puncturedPlane_pathConnected P
  let : PathConnectedSpace (TopCat.of (V g)) := b.symm.surjective.pathConnectedSpace b.symm.continuous
  let : PreconnectedSpace ((Opens.toTopCat Btop).obj (V g)) := inferInstanceAs (PreconnectedSpace (TopCat.of (V g)))
  have hSheaf := ConcreteCategory.congr_hom (gaussianPrincipal_restrictBetti Y g J I) x
  change ρ Y g (α Y J x) = (totalBettiSheafIso (f₀ Y g) I 5).hom (pull j 5 x) at hSheaf
  rw [hSheaf]
  exact lerayEdge_zero_of_fibre_zero (f₀ Y g) I 5 s₀ hchart (pull j 5 x) h0

#print axioms gaussianPrincipal_restrictSignBetti
#print axioms gaussianPrincipal_lerayEdge_zero_of_fibre_zero

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
