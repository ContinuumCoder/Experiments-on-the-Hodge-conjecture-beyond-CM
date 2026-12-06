import MumfordUpstream.CubicWitnessCanonicalClosedStructure
import MumfordUpstream.CubicWitnessRegularClosedCoefficientJoin
import MumfordUpstream.CubicWitnessRegularResidueNativeStructure
/-! The native logarithmic restriction and residue in the closed comparison. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000


variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev P := TopCat.Sheaf.pushforward AddCommGrpCat.{0}
  (witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD)
private theorem applyNamedClosedCoefficient {C A : Type*} [Category C] [Category A]
    (P : C ⥤ A) {S T : A} {M N Q : C}
    (ω : S ⟶ P.obj M) (r : M ⟶ Q) {n : N ⟶ Q}
    {v : S ⟶ T} {d : T ⟶ P.obj N} {e : T ⟶ P.obj Q}
    (h₂ : d ≫ P.map n = e)
    {ω' : S ⟶ P.obj M} {m : M ⟶ N}
    (h₁ : ω' ≫ P.map m = v ≫ d)
    (hω : ω = ω') (hr : r = m ≫ n) : ω ≫ P.map r = v ≫ e := by
  rw [hω,hr,P.map_comp,← Category.assoc ω',h₁,Category.assoc,h₂]

set_option linter.defProp false in
def witnessCompactRegularClosedCoefficient_namedTerm (q : ℕ) :=
  applyNamedClosedCoefficient (P h₀ h₁ hA hdet D hD)
    (witnessCompactLogToRegularAnalyticTerm h₀ h₁ hA hdet D hD
      (witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm) (q+1))
    (witnessRegularAnalyticResidueNative q)
    (witnessCompactRegularClosedCoefficient_transportCanonical h₀ h₁ hA hdet D hD q)
    (witnessCompactRegularClosedCoefficient_old_join h₀ h₁ hA hdet D hD hForm q) rfl rfl

#print axioms witnessCompactRegularClosedCoefficient_namedTerm

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
