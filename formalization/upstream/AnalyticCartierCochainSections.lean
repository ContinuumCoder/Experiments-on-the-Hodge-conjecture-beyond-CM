import MumfordUpstream.AnalyticCartierLogCochain
import MumfordUpstream.NativeHolomorphicExteriorPullback

/-! Sections of the pushed holomorphic complex are normalized by the
native holomorphic differential and the literal sheafification unit. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {U Y : Over complexBase} (j : U ⟶ Y) [IsOpenImmersion j.left]
  [IsIntegral U.left] [Smooth U.hom] [IsIntegral Y.left] [Smooth Y.hom]

private abbrev M := RegularSmoothness.NativeModel U

theorem analyticOpenHolomorphicCochains_d_apply (V : Opens (schemeComplexPoints Y)) (q : ℕ)
    (a : DeRhamComplex.forms M (preimageOpen j V) q) :
    let b := SheafSections.holomorphicSheafSectionIso M (schemeComplexPoints U) (preimageOpen j V)
    ((analyticOpenHolomorphicCochains j).d q (q+1)).hom.app (op V) ((b q).hom a) =
      (b (q+1)).hom (DeRhamComplex.differential M (preimageOpen j V) q a) := by
  intro b
  let N := schemeComplexPoints U
  let A := preimageOpen j V
  let E := RegularSmoothness.NativeModel U
  let u := (SheafComplex.complexSheafificationAdjunction N).unit.app (Presheaf.presheafComplex E N)
  have he := congrArg (fun f => f.app (op A)) (u.comm q (q+1))
  have h := ConcreteCategory.congr_hom (C := ModuleCat.{0} ℂ) he
    (show ((Presheaf.presheafComplex E N).X q).obj (op A) from a)
  change ((SheafComplex.sheafComplex E N).d q (q+1)).hom.app (op A) ((b q).hom a) = _
  change ((SheafComplex.sheafComplex E N).d q (q+1)).hom.app (op A) ((b q).hom a) =
    (b (q+1)).hom ((DeRhamComplex.complex E A).d q (q+1) a) at h
  have hD : (DeRhamComplex.complex E A).d q (q+1) =
      ModuleCat.ofHom (DeRhamComplex.differential E A q) :=
    CochainComplex.of_d (fun n => ModuleCat.of ℂ (DeRhamComplex.forms E A n))
      (fun n => ModuleCat.ofHom (DeRhamComplex.differential E A n)) q
  exact h.trans (congrArg (b (q+1)).hom (ConcreteCategory.congr_hom hD a))

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange)

theorem analyticCartierLogOrdinaryTermMap_apply (V : Opens (schemeComplexPoints Y)) (q : ℕ)
    (a : (analyticCartierLogAdditiveTerm i hI q).presheaf.obj (op V)) :
    (analyticCartierLogOrdinaryTermMap j i hI h q).hom.app (op V) a =
      (SheafSections.holomorphicSheafSectionIso M (schemeComplexPoints U) (preimageOpen j V) q).hom
        ((analyticCartierLogComplementMap j i q hI h).val.app (op V) a) :=
  ModuleForget.holomorphicModuleSheafForgetIso_apply M (schemeComplexPoints U) (preimageOpen j V) q _

#print axioms analyticOpenHolomorphicCochains_d_apply
#print axioms analyticCartierLogOrdinaryTermMap_apply

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
