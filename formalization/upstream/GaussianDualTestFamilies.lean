import MumfordUpstream.GaussianHilbertTestCoverage
import MumfordUpstream.CurveTestFamiliesCommonOpen

/-! A single good parameter open supports all compact tests from a
finite list of Gaussian Hilbert multisections. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.CurveConstantExtension
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution.CM.Abelian

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

private structure CompactTests (W : Variety)
    (covers : ∀ {J : Type} {R : J → Variety}, (∀ j, (R j).toOver ⟶ W.toOver) → Prop) where
  Index : Type
  finite : Fintype Index
  source : Index → Variety
  map : ∀ i, (source i).toOver ⟶ W.toOver
  dimension : ∀ i, (source i).complexDimension = 3
  support : covers map

private theorem exists_multisectionTests
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]}
    {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {Z₀ : DimensionCycleSupport F₀.F 2}
    (D : GaussianSurfaceMultisection Y F₀ g Z₀)
    [hS : Smooth (Y.parameter.left ∣_ S g)] [hI : GaussianIntegralPrincipalFibres Y g]
    (resolve : ResolutionInput) (hW : Y.W.complexDimension = 5) :
    Nonempty (CompactTests Y.W (fun {_ _} b =>
      GaussianDualTestCovers Y (Z := fun _ : Unit => Z₀) (fun _ => D) b g (dvd_refl g))) := by
  rcases D with ⟨P,H,anchor,G,U,⟨D,hAnchor,hClass⟩⟩
  let M : GaussianSurfaceMultisection Y F₀ g Z₀ := ⟨P,H,anchor,G,U,⟨D,hAnchor,hClass⟩⟩
  obtain ⟨A,hA,R,a,hDim,hSupp⟩ := @exists_gaussianHilbertCompactSurfaceTests p Y P H G U g D hS hI resolve hW
  refine ⟨⟨A,hA,R,a,hDim,?_⟩⟩
  intro _ c hc F t ht z hz
  exact hSupp c hc F t ht (gaussianHilbertTestSheet_componentDimensionLE M c hc F t ht) z hz

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀}
  {I : Type} [Fintype I] {Z : I → DimensionCycleSupport F₀.F 2}
  (M : ∀ i, GaussianSurfaceMultisection Y F₀ g (Z i))

/-- Resolve the finitely many supports for all dual multisections and
retain their generic-point images over one common good open. -/
theorem exists_gaussianDualTestFamilies
    [Smooth (Y.parameter.left ∣_ S g)] [GaussianIntegralPrincipalFibres Y g]
    (hg : g ≠ 0) (hW : Y.W.complexDimension = 5)
    (resolve : ResolutionInput) (log : EquivariantProjectiveLogResolutionForInvolution) :
    ∃ (d : ℂ[X]) (_ : d ≠ 0) (hd : g ∣ d) (J : Type) (_ : Fintype J)
      (R : J → Variety) (b : ∀ j, (R j).toOver ⟶ Y.W.toOver),
      (∀ j, (R j).complexDimension = 3 ∧ IsDominant (b j ≫ Y.parameter).left ∧
        Smooth ((b j ≫ Y.parameter).left ∣_ S d)) ∧
      GaussianDualTestCovers Y M b d hd := by
  classical
  let tests (i : I) := (exists_multisectionTests Y (M i) resolve hW).some
  letI (i : I) : Fintype (tests i).Index := (tests i).finite
  let T := Σ i, (tests i).Index
  let C (j : T) := (tests j.1).source j.2
  let u (j : T) := (tests j.1).map j.2
  obtain ⟨d,hd,hgd,L,b,hGood,hKeep⟩ := exists_commonSmoothLogSurfaceTests Y.parameter C u
    (fun j => (tests j.1).dimension j.2) log g hg
  let J := {j : T // DenseRange (u j ≫ Y.parameter).left}
  letI : Fintype J := Fintype.ofFinite J
  refine ⟨d,hd,hgd,J,inferInstance,L,b,fun j => ⟨(hGood j).1,(hGood j).2.1,(hGood j).2.2.1⟩,?_⟩
  intro i c hc F t ht z hz
  let hc' := gaussianPrincipalParameterOpen_le_of_dvd hgd hc
  let w := (F.iso.hom ≫ CategoryTheory.Limits.pullback.fst Y.parameter.left
    (finiteParameterPoint c).left) z.val
  obtain ⟨j,hj⟩ := (tests i).support () c hc' F t ht z hz
  have hw : Y.parameter.left w ∈ S d := gaussianCompactFibrePoint_parameter_mem Y d c hc F z.val
  exact hKeep w hw ⟨⟨i,j⟩,hj⟩

#print axioms exists_gaussianDualTestFamilies

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
