import MumfordUpstream.ClosedOpenAnalyticLogOrdinaryCoefficient
import MumfordUpstream.ClosedOpenAnalyticPath

/-! The closed residue restriction with its scheme morphisms and the
complex structure on the original closed subscheme specified. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Inv {X : Scheme.{0}} (J : X.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev T (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
private abbrev a (X : Over complexBase) := Analytification.Base.analytificationMap X

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  (f : X ⟶ Y) [IsOpenImmersion f.left] {C : Scheme.{0}}
  (i : C ⟶ Y.left) {D : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
  (j : D ⟶ X) [IsClosedImmersion j.left] (v : D ⟶ Over.mk (i ≫ Y.hom)) [IsOpenImmersion v.left]
  (h : j.left ≫ f.left = v.left ≫ i)
  {I : C.IdealSheafData} (hI : Inv I)
  (hB : Inv ((⊤ : X.left.IdealSheafData).comap j.left))
  (hU : ∀ x : I.subscheme, I.subschemeι x ∉ v.left.opensRange) (q : ℕ)

private abbrev j₀ := closedMapFromComposedStructure X j.left
private abbrev v₀ := closedAffineOpenMap f i j.left v.left h
private abbrev i₀ := closedMapFromComposedStructure Y i
private abbrev k := a X ≫ f.left.base
private abbrev h₀ := closedOpenAnalyticPath_ofSchemes f i j.left v.left h

local instance closedLogSchemesOldSmooth : Smooth (j.left ≫ X.hom) :=
  (Over.w j).symm ▸ (inferInstance : Smooth D.hom)
local instance closedLogSchemesOverIntegral {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ complexBase) :
    IsIntegral (Over.mk s).left := inferInstanceAs (IsIntegral X)
local instance closedLogSchemesOverSmooth {X : Scheme.{0}} (s : X ⟶ complexBase) [Smooth s] :
    Smooth (Over.mk s).hom := inferInstanceAs (Smooth s)
local instance closedLogSchemesOldOpen : IsOpenImmersion (v₀ f i j v h).left :=
  closedAffineOpenMap_isOpenImmersion f i j.left v.left h
local instance closedLogSchemesOldClosed : IsClosedImmersion (j₀ j).left :=
  closedMapFromComposedStructure_isClosed X j.left

set_option linter.defProp false in
def closedOpenAnalyticLogOrdinaryCoefficient_onSchemes :=
  closedOpenAnalyticLogOrdinaryCoefficient_normalized_unitIso f (i₀ i) (j₀ j) (v₀ f i j v h) h
    hI hB (Scheme.IdealSheafData.comap_top j.left) hU q (h₀ f i j v h)

set_option linter.defProp false in
def closedOpenAnalyticLogOrdinaryCoefficient_newStructure
    (h₁ : schemeComplexPointsFunctor.map j ≫ k f = (a D ≫ v.left.base) ≫ i.base) :=
  let j' : Over.mk D.hom ⟶ X := j
  let v' : Over.mk D.hom ⟶ Over.mk (i ≫ Y.hom) := v
  closedLogCoefficientInAmbient_structureChange (i₀ i) (k f) hI q (Over.w j)
    (v₀ f i j v h) v' (j₀ j) j' rfl rfl (h₀ f i j v h) h₁ hU hU

#print axioms closedOpenAnalyticLogOrdinaryCoefficient_onSchemes
#print axioms closedOpenAnalyticLogOrdinaryCoefficient_newStructure

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
