import MumfordUpstream.AffineCartierNumeratorKernelSheaf
import MumfordUpstream.AnalytifiedExteriorPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.ModuleExact
import OAI.AlgebraicGeometry.Comparison.Betti.ClosedImmersion.Module

/-! The analytified numerator of a logarithmic form on a smooth chart
is precisely a native holomorphic form with zero tangential restriction. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.Cubic MumfordUpstream.AffineNativeForms MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.ModuleExact
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open KaehlerDifferential Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable (A : Type) [CommRing A] [Algebra ℂ A] (g : A)

private abbrev Y := affineOver A
private abbrev X := affineOver (hypersurfaceRing g)
private abbrev divisor := affineOverMap (IsScalarTower.toAlgHom ℂ A (hypersurfaceRing g))

variable [IsIntegral (Y A).left] [Smooth (Y A).hom] [IsIntegral (X A g).left] [Smooth (X A g).hom]

private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification (Y A)
private abbrev J := ModulePushforwardSquare.analyticHolomorphicModulePushforward (divisor A g)

def affineAnalyticCartierNumerator (q : ℕ) (hg : IsRegular g) :=
  (L A).map (affineCartierLogNumeratorEmbedding A q g hg) ≫
    (Analytification.Term.analytifiedExteriorHolomorphicIso (Y A) q).hom

abbrev affineAnalyticHypersurfaceRestriction (q : ℕ) := holomorphicExteriorToPushforward (divisor A g) q

private instance divisor_closed : IsClosedImmersion (divisor A g).left :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

variable {ι : Type} [Fintype ι] [LinearOrder ι]

private abbrev algebraicRow (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (q : ℕ)
    (hg : IsRegular g) (hNormal : D ℂ A g = b i) := affineCartierNumeratorRestriction A b i q g hg hNormal

private def divisorPushforwardIso (q : ℕ) :
    (L A).obj ((Scheme.Modules.pushforward (divisor A g).left).obj (exteriorModuleSheaf (X A g) q)) ≅
      (J A g).obj (AnalytifiedForm.analyticHolomorphicFormModuleSheaf (X A g) q) :=
  (ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso (divisor A g)).app
    (exteriorModuleSheaf (X A g) q) ≪≫
  (J A g).mapIso (Analytification.Term.analytifiedExteriorHolomorphicIso (X A g) q)

private theorem affineAnalyticNumeratorRestriction_zero (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (hg : IsRegular g) (hNormal : D ℂ A g = b i) :
    affineAnalyticCartierNumerator A g q hg ≫ affineAnalyticHypersurfaceRestriction A g q = 0 := by
  let : (L A).Additive := holomorphicModuleAnalytification_additive (Y A)
  let : (L A).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
  let S := (algebraicRow A g b i q hg hNormal).map (L A)
  let m := divisorPushforwardIso A g q
  have h : (Analytification.Term.analytifiedExteriorHolomorphicIso (Y A) q).hom ≫
      affineAnalyticHypersurfaceRestriction A g q = S.g ≫ m.hom :=
    analytifiedExteriorHolomorphicIso_pullback (divisor A g) q
  change (S.f ≫ (Analytification.Term.analytifiedExteriorHolomorphicIso (Y A) q).hom) ≫ _ = 0
  rw [Category.assoc,h,← Category.assoc,S.zero,zero_comp]

def affineAnalyticNumeratorRestriction (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (q : ℕ)
    (hg : IsRegular g) (hNormal : D ℂ A g = b i) :=
  ShortComplex.mk (affineAnalyticCartierNumerator A g q hg) (affineAnalyticHypersurfaceRestriction A g q)
    (affineAnalyticNumeratorRestriction_zero A g b i q hg hNormal)

/-- Every native holomorphic numerator with zero pullback to the divisor
has a unique lift to the actual analytified Cartier module, as a sheaf. -/
theorem affineAnalyticNumeratorRestriction_shortExact (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (q : ℕ) (hg : IsRegular g) (hNormal : D ℂ A g = b i) :
    (affineAnalyticNumeratorRestriction A g b i q hg hNormal).ShortExact := by
  let : (L A).Additive := holomorphicModuleAnalytification_additive (Y A)
  let : (L A).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
  let S := (algebraicRow A g b i q hg hNormal).map (L A)
  let T := affineAnalyticNumeratorRestriction A g b i q hg hNormal
  let e := Analytification.Term.analytifiedExteriorHolomorphicIso (Y A) q
  let m := divisorPushforwardIso A g q
  let : PreservesFiniteLimits (L A) := holomorphicModuleAnalytification_preservesFiniteLimits (Y A)
  let : (L A).IsLeftAdjoint := holomorphicModuleAnalytification_isLeftAdjoint (Y A)
  have hS : S.ShortExact := (affineCartierNumeratorRestriction_shortExact A b i q g hg hNormal).map_of_exact (L A)
  let iso : S ≅ T := ShortComplex.isoMk (Iso.refl _) e m
    (by
      change 𝟙 _ ≫ (S.f ≫ e.hom) = S.f ≫ e.hom
      exact Category.id_comp _)
    (analytifiedExteriorHolomorphicIso_pullback (divisor A g) q)
  exact ShortComplex.shortExact_of_iso iso hS

#print axioms affineAnalyticNumeratorRestriction_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
