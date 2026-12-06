import MumfordUpstream.CurveFlatFamilyFundamentalCycle
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass

/-! Refined specialization of flat fundamental cycles over smooth
curves, expressed in the native scheme Betti groups. -/

namespace MumfordUpstream.FlatSurfaceCycleSpecialization

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Variety := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev dim {X : CS} [IsIntegral X.left] := TranscendenceDimension.schemeTranscendenceDimension X.hom
private abbrev Q := ModuleCat.of ℚ ℚ

local instance flatSurfaceSpecializationFibreSmooth (F : Variety) : Smooth F.toOver.hom :=
  F.presentation.smooth

/-- For a flat family over a nonsingular curve the refined intersection
with a fibre is its scheme-theoretic fibre cycle. Taking the cycle class
gives ordinary Betti restriction. See Fulton, Intersection Theory,
Sections 6.2 and 10.1. -/
def ClassicalFlatSurfaceCycleFibre : Prop :=
  ∀ {X S : CS} [IsIntegral S.left] [Smooth S.hom] [IsNoetherian S.left]
    [IsIntegral X.left] [Smooth X.hom] [IsNoetherian X.left] [MetrizableSpace (schemeComplexPoints X)]
    (f : X ⟶ S) (_ : dim (X := S) = 1) (_ : Smooth f.left) (_ : IsProper f.left)
    (I : X.left.IdealSheafData) [IsNoetherian I.subscheme]
    (_ : Flat (I.subschemeι ≫ f.left)) (_ : IsProper (I.subschemeι ≫ f.left))
    (s : schemeComplexPoints S) (F : Variety) [IsIntegral F.toOver.left] (v : F.toOver ⟶ X)
    (_ : IsPullback v.left F.toOver.hom f.left s.left)
    (hn : 3 + 2 = dim (X := X)) (hd : 2 + 2 = dim (X := F.toOver))
    [IsNoetherian F.toOver.left] [IsNoetherian (I.comap v.left).subscheme]
    (_ : ∀ C : irreducibleComponents I.subscheme,
      SupportDimension.supportTranscendenceDimension
        (irreducibleSetEquivPoints.symm (componentPoint X I C)) X.hom ≤ 3)
    (_ : ∀ C : irreducibleComponents (I.comap v.left).subscheme,
      SupportDimension.supportTranscendenceDimension
        (irreducibleSetEquivPoints.symm (componentPoint F.toOver (I.comap v.left) C)) F.toOver.hom ≤ 2),
    Betti.Scheme.schemeBettiMap Q 4 v
      (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass X 3 2 hn (subschemeCycle X I 3)) =
      GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F.toOver 2 2 hd
        (subschemeCycle F.toOver (I.comap v.left) 2)

#print axioms ClassicalFlatSurfaceCycleFibre

end
end MumfordUpstream.FlatSurfaceCycleSpecialization
