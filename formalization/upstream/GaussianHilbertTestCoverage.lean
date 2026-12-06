import MumfordUpstream.GaussianHilbertCompactSurfaceTests

/-! The coverage condition for compact tests on the Hilbert sheets. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

/-- An algebraic point of the displayed fibre lies over its specified
parameter, including when that point is a generic point of a support. -/
theorem gaussianCompactFibrePoint_parameter_mem
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (F : GaussianSmoothFibre Y c) (z : F.F.carrier) :
    Y.parameter.left ((F.iso.hom ≫ CategoryTheory.Limits.pullback.fst Y.parameter.left
      (finiteParameterPoint c).left) z) ∈ S g := by
  let r := CategoryTheory.Limits.pullback.snd Y.parameter.left (finiteParameterPoint c).left
  let x : PrimeSpectrum ℂ := r (F.iso.hom z)
  have h := congrArg (fun f => f (F.iso.hom z)) (CategoryTheory.Limits.pullback.condition
    (f := Y.parameter.left) (g := (finiteParameterPoint c).left))
  have hx : x = (schemeComplexPoints.basePoint : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  have hParameter : Y.parameter.left ((F.iso.hom ≫ CategoryTheory.Limits.pullback.fst
      Y.parameter.left (finiteParameterPoint c).left) z) =
      schemeComplexPoints.underlying (finiteParameterPoint c) :=
    h.trans (congrArg (fun q : PrimeSpectrum ℂ => (finiteParameterPoint c).left q) hx)
  exact hParameter.symm ▸ hc

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀}
  {I : Type} {Z : I → DimensionCycleSupport F₀.F 2}
  (M : ∀ i, GaussianSurfaceMultisection Y F₀ g (Z i))

private abbrev U (i : I) :=
  hilbertMultisectionSource (M i).hilbertFamily (M i).component (M i).multisection (PrimeSpectrum.basicOpen g)

/-- Every actual generic support on a selected Hilbert sheet belongs
to the scheme image of one of the test families. -/
abbrev GaussianDualTestCovers {J : Type} {R : J → Variety}
    (b : ∀ j, (R j).toOver ⟶ Y.W.toOver) (d : ℂ[X]) (h : g ∣ d) : Prop :=
  ∀ (i : I) (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S d)
    (F : GaussianSmoothFibre Y c) (t : schemeComplexPoints (U Y M i))
    (ht : schemeComplexPoints.map (M i).completion.parameter (schemeComplexPoints.map (M i).completion.immersion t)
      = finiteParameterPoint c) (z : SchemeDimensionCyclePoint F.F.toOver.hom 2),
    z ∈ (gaussianHilbertTestSheetCycle (M i) c (gaussianPrincipalParameterOpen_le_of_dvd h hc) F t ht).support →
      ∃ j, (F.iso.hom ≫ CategoryTheory.Limits.pullback.fst Y.parameter.left
        (finiteParameterPoint c).left) z.val ∈ Set.range (b j).left

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
