import MumfordUpstream.AffineNativeCartierLogCochain

/-! The native analytic logarithmic complex of an adapted affine pair
maps to the derived pushforward of the actual ordinary complex constants. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AffineNativeForms
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] (g : A)
  [IsDomain (hypersurfaceRing g)] [Algebra.Smooth ℂ (hypersurfaceRing g)]

private abbrev Y := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev U := affinePrincipalComplementOver A g
private abbrev j := affinePrincipalComplementInclusion A g
private abbrev i := affineDivisorSchemeInclusion A g

variable [IsIntegral (U A g).left] [Smooth (U A g).hom] [IsOpenImmersion (j A g).left]
  [Module.Free A Ω[A⁄ℂ]] {ι : Type} [Fintype ι] [LinearOrder ι]
  (b : Basis ι A Ω[A⁄ℂ]) (k : ι) (hg : IsRegular g) (hNormal : KaehlerDifferential.D ℂ A g = b k)

private abbrev T (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev C := AddCommGrpCat.{0}

local instance affinePairAnalyticDerived (X : Over complexBase) : HasDerivedCategory ((T X).Sheaf C) :=
  HasDerivedCategory.standard _

private abbrev J := TopCat.Sheaf.pushforward C (schemeComplexPointsFunctor.map (j A g))
private abbrev I := affineDivisorSchemeInclusion_invertible A g hg
private abbrev h := affinePrincipalComplement_divisor_disjoint A g

def affineNativeAnalyticCartierLogToComplement :
    DerivedCategory.Plus.Q.obj (positiveComplex (affineNativeAnalyticCartierLogComplex A g b k hg hNormal)) ⟶
      (J A g).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (positiveComplex (ordinaryComplexConstantCochain (U A g)))) := by
  let : ∀ q, Mono (analyticCartierLogOrdinaryTermMap (j A g) (i A g) (I A g hg) (h A g) q) :=
    affineNativeCartierLogOrdinaryTermMap_mono A g b k hg hNormal
  exact analyticCartierLogToDerivedComplement (j A g) (i A g) (I A g hg) (h A g)
    (affineNativeCartierLog_differential_on_stalk A g b k hg hNormal)

#print axioms affineNativeAnalyticCartierLogToComplement

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
