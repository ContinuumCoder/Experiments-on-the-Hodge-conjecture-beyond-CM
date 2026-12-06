import MumfordUpstream.CartierLogDifferentialBasis
import MumfordUpstream.CubicWitnessStrictBoundaryLogForms
import MumfordUpstream.CubicWitnessModificationSmooth

/-! The three actual Cartier logarithmic terms on the resolved cubic
pair and the exterior differential on each of them. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev T := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Eₓ := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD
private abbrev Sh {Y : Scheme.{0}} (L : Y.Modules) := (SheafOfModules.toSheaf Y.ringCatSheaf).obj L

def witnessCompactExceptionalLogDifferential (q : ℕ) :
    Sh (witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD q) ⟶
      Sh (witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD (q+1)) := by
  let Z := Y h₀ h₁ hA hdet D hD
  let : Smooth Z.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact cartierLogDifferentialOnBasis (Z := Z) (I := E h₀ h₁ hA hdet D hD)
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD) q
    (affineLogDifferentialChart_isBasis Z _ (witnessCompactExceptionalIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD))

def witnessCompactCrossingLogDifferential
    (hJ : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (J h₀ h₁ hA hdet D hD)) (q : ℕ) :
    Sh (witnessCompactCrossingLogForms h₀ h₁ hA hdet D hD hJ q) ⟶
      Sh (witnessCompactCrossingLogForms h₀ h₁ hA hdet D hD hJ (q+1)) := by
  let Z := Y h₀ h₁ hA hdet D hD
  let : Smooth Z.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact cartierLogDifferentialOnBasis (Z := Z) (I := T h₀ h₁ hA hdet D hD)
    (witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD hJ) q
    (affineLogDifferentialChart_isBasis Z _ (by
      intro x
      obtain ⟨W,hW,g,t,hg,ht,_,_,h⟩ :=
        witnessCompactCrossingIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hJ x
      exact ⟨W,hW,g*t,hg.mul ht,h⟩))

def witnessStrictBoundaryLogDifferential
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) (q : ℕ) :
    Sh (witnessStrictBoundaryLogForms h₀ h₁ hA hdet D hD q) ⟶
      Sh (witnessStrictBoundaryLogForms h₀ h₁ hA hdet D hD (q+1)) := by
  let Z := X h₀ h₁ hA hdet D hD
  let : Smooth Z.hom := hS
  exact cartierLogDifferentialOnBasis (Z := Z) (I := Eₓ h₀ h₁ hA hdet D hD)
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD) q
    (affineLogDifferentialChart_isBasis Z _ (witnessStrictBoundaryIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD))

#print axioms witnessCompactExceptionalLogDifferential
#print axioms witnessCompactCrossingLogDifferential
#print axioms witnessStrictBoundaryLogDifferential

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
