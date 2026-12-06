import MumfordUpstream.AnalyticCartierResidueScalar
import MumfordUpstream.CubicWitnessRegularResidueModule
import MumfordUpstream.CubicWitnessRegularResidueNativeStructure
import MumfordUpstream.CubicWitnessRegularAnalyticLog

/-! The actual residue coefficient of the regular cubic and its original
closed structure morphism both commute with complex scalars. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev A (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom] :=
  SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)
private abbrev M (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom] {J : Scheme.{0}}
    (c : J ⟶ Y.left)
    (h : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)) (q : ℕ) :=
  (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).obj (cartierLogModule Y c (q+1) h)

variable {D Y : Over complexBase} [IsIntegral D.left] [Smooth D.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (i : D ⟶ Y)

private abbrev D' := Over.mk (i.left ≫ Y.hom)
local instance residueTermScalarComposedSmooth : Smooth (i.left ≫ Y.hom) :=
  (Over.w i).symm ▸ (inferInstance : Smooth D.hom)
local instance residueTermScalarDomainIntegral : IsIntegral (D' i).left := inferInstanceAs (IsIntegral D.left)
local instance residueTermScalarDomainSmooth : Smooth (D' i).hom := residueTermScalarComposedSmooth i
private abbrev f : D' i ⟶ Y := closedMapFromComposedStructure Y i.left
private abbrev P (f : D' i ⟶ Y) := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
private abbrev N (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf (D' i) q

theorem analyticResidueOrdinaryCoefficientTransport_scalar (q : ℕ) (s : ℂ) :
    (analyticClosedOrdinaryScalar (f i) s).f q ≫ (analyticResidueOrdinaryCoefficientTransport i q).hom =
      (analyticResidueOrdinaryCoefficientTransport i q).hom ≫ (analyticClosedOrdinaryScalar i s).f q := by
  let i' : Over.mk D.hom ⟶ Y := i
  have h := analyticClosedOrdinaryStructureIso_scalar (Over.w i) (f i) i' rfl s
  exact congrArg (fun (k : analyticClosedOrdinaryComplex (f i) ⟶ analyticClosedOrdinaryComplex i) => k.f q) h

theorem analyticNativeResidue_scalar {J : Scheme.{0}} (c : J ⟶ Y.left)
    (h : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (q : ℕ) (s : ℂ) {ρ : M Y c h q ⟶ (P i (f i)).obj (N i q)}
    {r : analyticCartierLogAdditiveTerm c h (q+1) ⟶ (analyticClosedOrdinaryComplex (f i)).X q}
    (hr : r = (A Y).map ρ ≫ (analyticPushedOrdinaryFormForgetIso i.left q).hom) :
    analyticCartierLogScalarTerm c h (q+1) s ≫ (r ≫ (analyticResidueOrdinaryCoefficientTransport i q).hom) =
      (r ≫ (analyticResidueOrdinaryCoefficientTransport i q).hom) ≫ (analyticClosedOrdinaryScalar i s).f q := by
  have hA : analyticCartierLogScalarTerm c h (q+1) s ≫ r =
      r ≫ (analyticClosedOrdinaryScalar (f i) s).f q := by
    rw [hr]
    exact analyticModuleToClosedOrdinaryScalar (f i) q ρ s
  rw [← Category.assoc,hA,Category.assoc,analyticResidueOrdinaryCoefficientTransport_scalar i q s,Category.assoc]

#print axioms analyticNativeResidue_scalar

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
