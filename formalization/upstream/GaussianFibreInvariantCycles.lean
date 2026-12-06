import MumfordUpstream.ProjectiveGlobalInvariantDegreeThree
import MumfordUpstream.ProjectiveCurveSNCProductCharts
import MumfordUpstream.FiberLocalSystem
import MumfordUpstream.GaussianClassicalLocalSystems

/-! The invariant-cycle hypotheses for the compact Gaussian Leray
correction follow from degree-three global invariant cycles. The
degree-five invariance and compatibility of cup with continuation
are properties of the actual local systems. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.CurveDerivedPushforward Mumford.CurveFiberStalk
open Mumford.FiberBettiStalk Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.RationalLocalSystemMonodromy
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

local instance gaussianFibreDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev B := compactPeriodParameterLine

theorem gaussianFibreInvariantCycles
    (deligne : ProjectiveGlobalInvariantDegreeThree)
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    (hSmooth : Smooth (Y.parameter.left ∣_ (gaussianPrincipalParameterOpen g).opensRange))
    (hChart : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g))
    (s : schemeComplexPoints B)
    (hs : schemeComplexPoints.underlying s ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (F : Variety) (e : F.toOver ≅ actualComplexFibre Y.parameter s) :
    let j := e.hom ≫ complexFibreProjection Y.parameter s
    ∃ (I : Type) (M₃ : I → Module.End ℚ (F.rationalCohomology 3))
      (M₅ : I → Module.End ℚ (F.rationalCohomology 5)),
      (∀ γ x, M₅ γ (pullback j 5 x) = pullback j 5 x) ∧
      (∀ x, (∀ γ, M₃ γ x = x) → x ∈ (pullback j 3).range) ∧
      ∀ (L : Y.W.rationalCohomology 2) γ x,
        singularCohomologyCup (R := ℚ) (TopCat.of F.analyticSpace) 3 2 (M₃ γ x) (pullback j 2 L) =
          M₅ γ (singularCohomologyCup (R := ℚ) (TopCat.of F.analyticSpace) 3 2 x (pullback j 2 L)) := by
  intro j
  let X := gaussianPrincipalTotalSpace Y g
  let W := schemeComplexPointsFunctor.obj Y.W.toOver
  let S := (Opens.toTopCat (schemeComplexPointsFunctor.obj B)).obj (gaussianPrincipalAnalyticParameter g)
  let : StronglyLocallyContractibleSpace W :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
  let : MetrizableSpace W := inferInstanceAs (MetrizableSpace Y.W.analyticSpace)
  let : StronglyLocallyContractibleSpace X :=
    (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.stronglyLocallyContractibleSpace
  let : MetrizableSpace X := (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.isEmbedding.metrizableSpace
  let : LocallyPathConnectedSpace S := gaussianPrincipalParameter_locallyPathConnected g
  let f : X ⟶ S := gaussianPrincipalRestrictedMap Y g
  let u : S := ⟨s,nativeFibreParameter_mem_principal g s hs⟩
  let I := injectiveResolution (constantRationalSheaf X)
  let α : TopCat.of F.analyticSpace ≅ fiberSpace f u :=
    TopCat.isoOfHomeo (gaussianCompactFibreHomeomorph Y g s hs F e)
  let k := (gaussianPrincipalTotalOpen Y g).inclusion'
  let l := α.hom ≫ fiberInclusion f u
  have hlk : l ≫ k = pointsMap j := gaussianCompactFibreHomeomorph_inclusion Y g s hs F e
  have hpull (n : ℕ) (z : Y.W.rationalCohomology n) : PB l n (PB k n z) = pullback j n z := by
    have h := congrArg (fun (x : TopCat.of F.analyticSpace ⟶ W) => PB x n) hlk
    change PB (l ≫ k) n = PB (pointsMap j) n at h
    simp only [PB,Functor.singularCohomologyPullback_comp] at h
    exact ConcreteCategory.congr_hom h z
  have hIso (n : ℕ) (t : S) : IsIso (stalkToFiberBetti f t n) := by
    apply stalkToFiberBetti_isIso
    intro V ht
    obtain ⟨U,hu,hUV,_,hEach⟩ := hChart t V ht
    exact ⟨U,hu,hUV,hEach t hu⟩
  let hL (n : ℕ) := Mumford.FiberLocalSystem.directImage_hasLocalGermBasis f I n hChart
  let M₃ := geometricFibreMonodromy I α 3 (hIso 3 u) (hL 3)
  let M₅ := geometricFibreMonodromy I α 5 (hIso 5 u) (hL 5)
  refine ⟨Path.Homotopic.Quotient u u,M₃,M₅,?_,?_,?_⟩
  · intro γ x
    rw [← hpull 5 x]
    exact geometricFibreMonodromy_fixes_restriction I α 5 (hIso 5) (hL 5) γ (PB k 5 x)
  · intro x hx
    let E := geometricFibreReadoutEquiv I α 3 (hIso 3 u)
    let v := E.symm x
    have hv (γ : Path.Homotopic.Quotient u u) :
        (pathTransport _ (hL 3)).along γ v = v := by
      apply E.injective
      exact (hx γ).trans (E.apply_symm_apply x).symm
    obtain ⟨z,hz⟩ := deligne Y.W Y.parameter _ (gaussianPrincipalAnalyticParameter g)
      (gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen g) hSmooth I (hL 3) u v hv
    refine ⟨z,?_⟩
    calc
      pullback j 3 z = PB l 3 (PB k 3 z) := (hpull 3 z).symm
      _ = PB α.hom 3 (PB (fiberInclusion f u ≫ k) 3 z) := by
        have h := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q α.hom
          (fiberInclusion f u ≫ k) 3) z
        rw [← Category.assoc,show α.hom ≫ fiberInclusion f u = l from rfl] at h
        exact (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q l k 3) z).symm.trans h
      _ = E v := congrArg (fun q => PB α.hom 3 q) hz
      _ = x := E.apply_symm_apply x
  · intro L γ x
    rw [← hpull 2 L]
    exact geometricFibreMonodromy_cup (p := 3) (q := 2) I α (hIso 3 u) (hIso 5 u)
      (hL 3) (hL 5) γ (PB k 2 L) x

#print axioms gaussianFibreInvariantCycles

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
