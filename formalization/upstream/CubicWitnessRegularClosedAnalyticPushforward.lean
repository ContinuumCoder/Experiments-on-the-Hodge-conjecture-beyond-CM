import MumfordUpstream.CubicWitnessRegularAnalyticResidueCochains
import MumfordUpstream.CubicWitnessNormalizedAnalyticResidueSquare
import MumfordUpstream.AdditiveHolomorphicPushforwardIsoReadout

/-! The actual closed cochain target of the regular analytic residue,
viewed on the analytic strict divisor itself. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.TopologicalCochainPushforward MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2850000
set_option maxRecDepth 12500

private abbrev B := AddCommGrpCat.{0}
private abbrev D := witnessOriginalRegularOver
private abbrev Y := witnessRegularAmbientOver
private abbrev T := schemeComplexPointsFunctor.obj D
private abbrev Z := schemeComplexPointsFunctor.obj Y
private abbrev E := RegularSmoothness.NativeModel D
private abbrev e := ComplexShape.embeddingUpIntGE 0
private abbrev f := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev P (f : T ⟶ Z) := TopCat.Sheaf.pushforward B f
local instance regularClosedAnalyticChart : ChartedSpace E T :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints D))
local instance regularClosedAnalyticManifold : IsManifold 𝓘(ℂ,E) ∞ T :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints D))
local instance regularClosedAnalyticPAdd : (P f).Additive := ⟨by intros; rfl⟩
local instance regularClosedAnalyticPZero : (P f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance regularClosedAnalyticFAdd : (complexSheafUnderlying T).Additive :=
  complexSheafUnderlying_additive T
local instance regularClosedAnalyticFZero : (complexSheafUnderlying T).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩

private abbrev H := Holomorphic.SheafComplex.sheafComplex E T
private abbrev F := complexSheafUnderlying T
private abbrev Q := ((F.mapHomologicalComplex (.up ℕ)).obj H)
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev L := additiveHolomorphicPlus T E

def witnessRegularClosedHolomorphicPlusIso :
    positiveComplex K ≅ (P f).mapCochainComplexPlus.obj L := by
  let a := Complex.Extension.mapExtendIso (P f) e Q
  let b := Complex.Extension.mapExtendIso F e H
  exact (CochainComplex.Plus.fullyFaithfulι (Z.Sheaf B)).preimageIso
    (a.symm ≪≫ ((P f).mapHomologicalComplex (.up ℤ)).mapIso b.symm)

set_option linter.defProp false in
def witnessRegularClosedHolomorphicPlusIso_read (q : ℕ) :=
  additiveHolomorphicPushforwardPlusIso_hom_f_read (X := T) (Y := Z) f E q

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (b : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hb : ∀ j i, (b j i).IsHomogeneous 2)

theorem witnessRegularClosedAnalyticPath :
    f ≫ witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet b hb =
      (Analytification.Base.analytificationMap D ≫ (witnessOriginalRegularInStrict h₀ h₁ hA hdet b hb).left.base) ≫
        (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet b hb).base := by
  let a := Analytification.Base.analytificationMap Y
  let c := Analytification.Base.analytificationMap D
  let k := (witnessRegularAmbientToModification h₀ h₁ hA hdet b hb).left.base
  let u := (witnessOriginalRegularInStrict h₀ h₁ hA hdet b hb).left.base
  let j := (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet b hb).base
  let i := witnessRegularDivisorInclusion.left.base
  have h₁' : f ≫ a = c ≫ i := Analytification.Base.analytificationMap_naturality witnessRegularDivisorInclusion
  have h₂ : i ≫ k = u ≫ j :=
    congrArg (fun m => m.base) (witnessOriginalRegularDivisorSquare h₀ h₁ hA hdet b hb)
  change f ≫ a ≫ k = (c ≫ u) ≫ j
  exact (Category.assoc f a k).symm.trans
    ((congrArg (· ≫ k) h₁').trans ((Category.assoc c i k).trans
      ((congrArg (c ≫ ·) h₂).trans (Category.assoc c u j).symm)))

#print axioms witnessRegularClosedHolomorphicPlusIso_read
#print axioms witnessRegularClosedAnalyticPath

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
