import MumfordUpstream.ClosedOpenAnalyticLogOnSchemes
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

private theorem useCanonicalClosedCoefficient {C A : Type*} [Category C] [Category A]
    (F : C ⥤ A) {Y : A} {S T : C} {u : Y ⟶ F.obj S} {v : Y ⟶ F.obj T}
    {z : S ⟶ T} (h : u ≫ F.map z = v) (z' : S ⟶ T) (hz : z = z') :
    u ≫ F.map z' = v := by rw [← hz,h]

set_option linter.defProp false in
def closedOpenAnalyticLogOrdinaryCoefficient_canonicalStructure
    (h₁ : schemeComplexPointsFunctor.map j ≫ k f = (a D ≫ v.left.base) ≫ i.base) :=
  useCanonicalClosedCoefficient (P (k f))
    (closedOpenAnalyticLogOrdinaryCoefficient_newStructure f i j v h hI hU q h₁)
    (analyticResidueOrdinaryCoefficientTransport j q).hom rfl

#print axioms closedOpenAnalyticLogOrdinaryCoefficient_canonicalStructure

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
