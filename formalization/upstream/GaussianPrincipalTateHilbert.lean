import MumfordUpstream.GaussianCofiniteTateFibres
import MumfordUpstream.GaussianRationalSmoothFibre
import MumfordUpstream.ProjectiveCurveSNCProductCharts
import MumfordUpstream.GaussianSmoothGeometricIntegral

/-! The actual Tate quotient admits a basis from surfaces that spread in
the relative Hilbert scheme, over the same principal base as the Leray
product charts. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set Polynomial
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicDivisorGlobal
open MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

def GaussianPrincipalSurfaceBasis : Prop :=
  ∃ (g : ℂ[X]), g ≠ 0 ∧ Polynomial.X ∣ g ∧
    Smooth (Y.parameter.left ∣_ (gaussianPrincipalParameterOpen g).opensRange) ∧
    GeometricallyIntegral (Y.parameter.left ∣_ (gaussianPrincipalParameterOpen g).opensRange) ∧
    (∀ c : ℂ, g.eval c ≠ 0 → Nonempty (GaussianSmoothFibre Y c)) ∧
    ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g) ∧
    ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ∧
    ∃ (c : ℂ) (_ : g.eval c ≠ 0) (F : GaussianSmoothFibre Y c)
      (n : ℕ) (T : Fin n → DimensionCycleSupport F.F 2),
      let v := fun i => gaussianActualFibreOddRestriction Y c F (T i).rationalCycleClass
      LinearIndependent ℚ v ∧ Submodule.span ℚ (range v) = ⊤ ∧ ∀ i, SurfaceHilbertMultisection F (T i)

/-- The choice of very general parameter for the Hilbert scheme is made
after the certified affine open has been selected and on that same open. -/
theorem exists_gaussianPrincipalTateHilbertBasis
    (D : CompactSNCBoundary Y.W Y.openChart) (hW : Y.W.complexDimension = 5)
    (hp : Function.Injective p)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (reduced : SmoothComplexSchemeIsReduced) (dim : DimensionOfDominantSmoothProjectiveCurveFibre)
    (constancy : SmoothProperGeometricConnectedness)
    (fano : SmoothQuarticDoubleSolidModel) (ghs : RationalConnectivityFromAffineGeneralFibres)
    (isotopy : ProjectiveSNCIsotopy) (conteMurre : ConteMurreForRationallyConnectedFourfolds)
    (H : AbsoluteIntersectionHodgeReadout) (MHS : DeligneSmoothWeightFour)
    (saito : SaitoProjectiveIntersectionRestriction H MHS)
    (resolve : ProjectiveCommonMarkedResolution) (decomp : IsolatedFourfoldDecompositionImage)
    (bad : Set ℂ) (hBad : bad.Finite)
    (hCubic : ∀ c ∉ bad,
      let q := gaussianCubicParameter p c
      c ≠ 0 ∧ cubicProjectiveJacobianLocus (cubicCoefficientsAt p (c ^ 2)) =
        range (movingSectionAmbientPoint q.rows q.2) ∧
      IsIntegral (cubicDivisorScheme (cubicCoefficientsAt p (c ^ 2))) ∧
      ∀ x : cubicFamilyIntersectionCohomology q 4,
        cubicFamilyIH4Sign q x = -x → x ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2) :
    GaussianPrincipalSurfaceBasis Y := by
  classical
  obtain ⟨d,hd,_,hF⟩ := exists_gaussianRationalSmoothFibres Y fano ghs smooth density reduced dim hp hW 1 one_ne_zero
  obtain ⟨g,hg,hdg,hX,hAvoid,hSmooth,hCompact,hMarked⟩ :=
    gaussianSNC_principalProductCharts_avoiding isotopy Y D smooth d hd bad hBad
  have hEval (c : ℂ) (hc : g.eval c ≠ 0) : d.eval c ≠ 0 := by
    obtain ⟨e,he⟩ := hdg
    rw [he,eval_mul,mul_ne_zero_iff] at hc
    exact hc.1
  let F (c : ℂ) (hc : g.eval c ≠ 0) := (hF c (hEval c hc)).some
  let L (c : ℂ) : ModuleCat.{0} ℚ := if hc : g.eval c ≠ 0 then
    ModuleCat.of ℚ (gaussianActualFibreOddSpace Y c (F c hc)) else ModuleCat.of ℚ ℚ
  have hL (c : ℂ) (hc : g.eval c ≠ 0) :
      L c = ModuleCat.of ℚ (gaussianActualFibreOddSpace Y c (F c hc)) := dif_pos hc
  let E (c : ℂ) (hc : g.eval c ≠ 0) : ModuleCat.of ℚ (gaussianActualFibreOddSpace Y c (F c hc)) ≅ L c :=
    eqToIso (hL c hc).symm
  letI (c : ℂ) : FiniteDimensional ℚ (L c) := by
    by_cases hc : g.eval c ≠ 0
    · rw [hL c hc]
      let : FiniteDimensional ℚ ((F c hc).F.rationalCohomology 4) :=
        integralProjective_cohomology_finite (F c hc).F 4
      change FiniteDimensional ℚ (gaussianActualFibreOddSpace Y c (F c hc))
      exact Module.Finite.of_surjective (gaussianActualFibreOddRestriction Y c (F c hc))
        (by intro a; obtain ⟨x,hx⟩ := a.property; exact ⟨x,Subtype.ext hx⟩)
    · change FiniteDimensional ℚ (if h : g.eval c ≠ 0 then _ else _ : ModuleCat.{0} ℚ)
      rw [dif_neg hc]
      infer_instance
  let q (c : ℂ) (hc : g.eval c ≠ 0) : (F c hc).F.rationalCohomology 4 →ₗ[ℚ] L c :=
    (E c hc).hom.hom.comp (gaussianActualFibreOddRestriction Y c (F c hc))
  have hQ (c : ℂ) (hc : g.eval c ≠ 0) : ((F c hc).F.rationalHodgeClasses 2).map (q c hc) = ⊤ := by
    obtain ⟨hn,hJ,hI,hType⟩ := hCubic c (hAvoid c hc)
    have h := gaussianActualFibreOddRestriction_map_hodgeClasses_of_cubic Y c hp hn hJ hI H MHS
      saito resolve decomp hType (F c hc)
    change ((F c hc).F.rationalHodgeClasses 2).map ((E c hc).hom.hom.comp _) = _
    rw [Submodule.map_comp,h,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (ModuleCat.epi_iff_surjective (E c hc).hom |>.mp inferInstance)
  obtain ⟨c,hc,n,T,hInd,hSpan,hSpread⟩ := exists_gaussianSurfaceBasisWithHilbertMultisections Y g hg
    conteMurre F L q hQ
  let e := (E c hc).toLinearEquiv
  let y (i : Fin n) := gaussianActualFibreOddRestriction Y c (F c hc) (T i).rationalCycleClass
  have hImage (i : Fin n) : q c hc (T i).rationalCycleClass = e (y i) := rfl
  have hFib (c : ℂ) (hc : g.eval c ≠ 0) : Nonempty (GaussianSmoothFibre Y c) := ⟨F c hc⟩
  have hGeo := gaussianSmoothPrincipalRestriction_geometricallyIntegral constancy Y g hg hSmooth hFib
  refine ⟨g,hg,hX,hSmooth,hGeo,hFib,hCompact,hMarked,c,hc,F c hc,n,T,?_,?_,hSpread⟩
  · change LinearIndependent ℚ y
    have heq : e.symm.toLinearMap ∘ (fun i => q c hc (T i).rationalCycleClass) = y := by
      funext i
      change e.symm (q c hc (T i).rationalCycleClass) = y i
      rw [hImage,e.symm_apply_apply]
    rw [← heq]
    exact hInd.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  · have hSpan' : Submodule.span ℚ (range (fun i => e (y i))) = ⊤ := by simpa only [hImage] using hSpan
    have he : (Submodule.span ℚ (range y)).map e.toLinearMap = ⊤ := by
      rw [Submodule.map_span]
      rw [← Set.range_comp]
      exact hSpan'
    apply top_unique
    intro x _
    obtain ⟨a,ha,heq⟩ := (show e x ∈ (Submodule.span ℚ (range y)).map e.toLinearMap from he.symm ▸ Submodule.mem_top)
    exact e.injective heq ▸ ha

#print axioms exists_gaussianPrincipalTateHilbertBasis

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
