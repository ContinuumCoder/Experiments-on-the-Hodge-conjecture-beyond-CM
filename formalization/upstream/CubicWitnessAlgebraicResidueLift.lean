import MumfordUpstream.CubicWitnessFilteredResidueLift
import MumfordUpstream.CubicWitnessStrictFilteredLogComparison
import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import MumfordUpstream.AlgebraicTopFiltrationVanishing
import MumfordUpstream.DerivedConstantSectionClass

/-! Classes of the ordinary projective algebraic Hodge filtration
give classes in the compact logarithmic residue target. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial Opposite
open AlgebraicExteriorModuleSheaf CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev J (T : TopCat.{0}) := Opens.grothendieckTopology T
private abbrev F (T : TopCat.{0}) := Sheaf.Γ (J T) C
private abbrev G (T : TopCat.{0}) := Sheaf.Γ (J T) Ab
private abbrev SC (T : TopCat.{0}) := Sheaf (J T) C
private abbrev SA (T : TopCat.{0}) := Sheaf (J T) Ab

local instance algebraicResidueLiftComplexSheafDerived (T : TopCat.{0}) : HasDerivedCategory.{1} (SC T) := HasDerivedCategory.standard _
local instance algebraicResidueLiftAdditiveSheafDerived (T : TopCat.{0}) : HasDerivedCategory.{1} (SA T) := HasDerivedCategory.standard _
local instance algebraicResidueLiftVectorDerived : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance algebraicResidueLiftAdditiveDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance algebraicResidueLiftVectorSectionsAdditive (T : TopCat.{0}) : (F T).Additive :=
  (constantSheafΓAdj (J T) C).right_adjoint_additive
local instance algebraicResidueLiftAdditiveSectionsAdditive (T : TopCat.{0}) : (G T).Additive :=
  (constantSheafΓAdj (J T) Ab).right_adjoint_additive

private abbrev H (T : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (G T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev Z := (X h₀ h₁ hA hdet D hD).left.toTopCat
private abbrev hS := witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev A₃ := algebraicTruncationComplexInt (X h₀ h₁ hA hdet D hD) 3
private def K : CochainComplex.Plus (SC (Z h₀ h₁ hA hdet D hD)) :=
  ⟨A₃ h₀ h₁ hA hdet D hD, ⟨3,
    AlgebraicTopFiltrationVanishing.truncation_isStrictlyGE (X h₀ h₁ hA hdet D hD) 3⟩⟩

/-- Inclusion of the projective truncation into the actual strict
logarithmic residue complex. -/
def witnessStrictOrdinaryToLogPlus :
    (complexSheafUnderlying (Z h₀ h₁ hA hdet D hD)).mapCochainComplexPlus.obj (K h₀ h₁ hA hdet D hD) ⟶
    witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm := by
  let a := witnessStrictFilteredLogComparison h₀ h₁ hA hdet D hD (hS h₀ h₁ hA hdet D hD hForm)
  exact (CochainComplex.Plus.ι _).preimage a

theorem witnessStrictOrdinaryToLogPlus_hom :
    (witnessStrictOrdinaryToLogPlus h₀ h₁ hA hdet D hD hForm).hom =
      witnessStrictFilteredLogComparison h₀ h₁ hA hdet D hD (hS h₀ h₁ hA hdet D hD hForm) := by
  change (CochainComplex.Plus.ι _).map (witnessStrictOrdinaryToLogPlus h₀ h₁ hA hdet D hD hForm) = _
  simp only [witnessStrictOrdinaryToLogPlus,Functor.map_preimage]

def witnessStrictAlgebraicF3LogClass
    (a : algebraicTruncatedCohomology (X h₀ h₁ hA hdet D hD) 4 3) :
    (H (Z h₀ h₁ hA hdet D hD) 4).obj (witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm) := by
  let T := Z h₀ h₁ hA hdet D hD
  let L := K h₀ h₁ hA hdet D hD
  let A := constantComplexSheaf (X h₀ h₁ hA hdet D hD)
  let u : (F T).obj A := ((constantSheafΓAdj (J T) C).unit.app (ModuleCat.of ℂ ℂ)) (1 : ℂ)
  let x := derivedConstantSectionClass (F T) L 4 a u
  let e := complexUnderlyingHypercohomologyIso T L 4
  exact (H T 4).map (witnessStrictOrdinaryToLogPlus h₀ h₁ hA hdet D hD hForm) (e.hom x)

#print axioms witnessStrictAlgebraicF3LogClass

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
