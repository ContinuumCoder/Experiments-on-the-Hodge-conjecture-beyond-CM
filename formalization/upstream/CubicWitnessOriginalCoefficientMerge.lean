import MumfordUpstream.CubicWitnessRegularDirectStructureChange

/-! The original ordinary restriction and the common-complement
restriction agree after the actual changes of structure and base. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

private abbrev P {T U : TopCat.{0}} (f : T ⟶ U) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f

private theorem pushforwardTransport_comp {X Z : TopCat.{0}} {f g h : X ⟶ Z}
    (e : f = g) (e' : g = h) (K : X.Sheaf AddCommGrpCat.{0}) :
    (eqToIso (congrArg (fun a => P a) e)).hom.app K ≫
      (eqToIso (congrArg (fun a => P a) e')).hom.app K =
      (eqToIso (congrArg (fun a => P a) (e.trans e'))).hom.app K := by
  subst g
  subst h
  exact Category.id_comp (𝟙 _)

private theorem mergeTransports {C : Type*} [Category C]
    {A B D K L : C} {m : A ⟶ B} {f : B ⟶ D} {g : A ⟶ K}
    {c : B ⟶ L} {u : L ⟶ K} {v : K ⟶ D} {w : L ⟶ D} {r : A ⟶ D}
    (hf : f = c ≫ w) (huv : u ≫ v = w) (hu : m ≫ c ≫ u = g) (hv : g ≫ v = r) :
    m ≫ f = r := by
  rw [hf,← huv]
  calc
    _ = (m ≫ c ≫ u) ≫ v := by simp only [Category.assoc]
    _ = _ := by rw [hu,hv]

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev V := witnessOriginalComplementOver
private abbrev T := TopCat.of (schemeComplexPoints V)
private abbrev H (q : ℕ) := (complexSheafUnderlying T).obj
  ((Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel V) T).X q)

set_option linter.defProp false in
def witnessOrdinaryOriginalAnalyticCoefficient_eq_direct (q : ℕ) :=
  mergeTransports
    (witnessOrdinaryNativeCoefficient_toFullOriginal h₀ h₁ hA hdet D hD q)
    (pushforwardTransport_comp (witnessRegularDirectAnalytic_base_eq h₀ h₁ hA hdet D hD)
      (witnessOriginalFullToCompactZariski_eq_direct h₀ h₁ hA hdet D hD) (H q))
    (witnessRegularDirectAnalytic_structureChange h₀ h₁ hA hdet D hD q)
    (witnessDirectReadoutOnOriginal h₀ h₁ hA hdet D hD q)

#print axioms witnessOrdinaryOriginalAnalyticCoefficient_eq_direct

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
