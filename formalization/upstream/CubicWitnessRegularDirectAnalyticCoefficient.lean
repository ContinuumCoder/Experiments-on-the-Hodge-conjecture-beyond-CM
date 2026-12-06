import MumfordUpstream.CubicWitnessOriginalFullNativeCoefficient
import MumfordUpstream.CubicWitnessRegularAnalyticToCommon
import MumfordUpstream.CubicWitnessRegularComplementExteriorTransport
import MumfordUpstream.OrdinaryAnalyticCoefficientStructureChange
import MumfordUpstream.CubicWitnessRegularLogAnalyticCoefficientNormalization

/-! The ordinary analytic coefficient through the common complement
equals direct restriction to the full original regular complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5300000
set_option maxRecDepth 15000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev V := witnessOriginalComplementOver
private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev a := Analytification.Base.analytificationMap V
private abbrev b := witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD
private abbrev c := witnessCommonOpenAnalyticToZariski h₀ h₁ hA hdet D hD
private abbrev j := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev e := inv (witnessModificationComplementProjection h₀ h₁ hA hdet D hD)
private abbrev i := witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD
private abbrev s := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev t := witnessOriginalFullToCompactZariski h₀ h₁ hA hdet D hD
private abbrev g {X Y : Over complexBase} (f : X ⟶ Y) := f.left.base
private abbrev P {T U : TopCat.{0}} (f : T ⟶ U) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
private abbrev F (Z : Scheme.{0}) := SheafOfModules.toSheaf Z.ringCatSheaf
private abbrev T := TopCat.of (schemeComplexPoints V)
private abbrev H (q : ℕ) := (complexSheafUnderlying T).obj
  ((Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel V) T).X q)

set_option maxHeartbeats 600000 in
private theorem topDirectDefEq :
    a ≫ g (i h₀ h₁ hA hdet D hD) = t h₀ h₁ hA hdet D hD := by
  rfl

set_option maxHeartbeats 700000 in
theorem witnessDirectReadoutOnOriginal (q : ℕ) :
    ordinaryAnalyticDirectCoefficient (i h₀ h₁ hA hdet D hD) q ≫
      (eqToIso (congrArg (fun z => P z) (witnessOriginalFullToCompactZariski_eq_direct h₀ h₁ hA hdet D hD))).hom.app
        (H q) = witnessRegularOriginalFullAnalyticCoefficient h₀ h₁ hA hdet D hD q := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext O
  apply ConcreteCategory.hom_ext
  intro x
  rfl

#print axioms witnessDirectReadoutOnOriginal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
