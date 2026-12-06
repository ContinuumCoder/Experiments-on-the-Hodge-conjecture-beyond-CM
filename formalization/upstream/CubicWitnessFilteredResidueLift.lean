import MumfordUpstream.CubicWitnessResidueHypercohomology
import MumfordUpstream.CartierFilteredFirstTwoTerms
import MumfordUpstream.TwoTermSignedPushforward
import MumfordUpstream.ClosedZariskiHypercohomology

/-! The filtered logarithmic complex on the strict transform maps to
the signed residue target. Its degree-four classes admit degree-five
residue lifts on the compact ambient modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open AlgebraicExteriorModuleSheaf CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.ClosedZariskiHypercohomology MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4700000
set_option maxRecDepth 10000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := Sheaf (Opens.grothendieckTopology X) Ab
private abbrev Γ₀ (X : TopCat.{0}) : Sh X ⥤ Ab := Sheaf.Γ (Opens.grothendieckTopology X) Ab

local instance filteredResidueLiftAdditiveDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance filteredResidueLiftSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (Sh X) := HasDerivedCategory.standard _
local instance filteredResidueLiftSectionsAdditive (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance filteredResidueLiftPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

private abbrev H (X : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ₀ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

private def shiftFourToFive (X : TopCat.{0}) (K : CochainComplex.Plus (Sh X)) :
    (H X 5).obj (K⟦(-1 : ℤ)⟧) ≅ (H X 4).obj K :=
  let Q := DerivedCategory.Plus.Q (C := Sh X)
  let R := (Γ₀ X).rightDerivedFunctorPlus
  let H₅ := DerivedCategory.Plus.homologyFunctor Ab 5
  H₅.mapIso (R.mapIso ((Q.commShiftIso (-1 : ℤ)).app K)) ≪≫
    H₅.mapIso ((R.commShiftIso (-1 : ℤ)).app (Q.obj K)) ≪≫
    (((DerivedCategory.Plus.homologyFunctor Ab 0).shiftIso (-1 : ℤ) 5 4 (by decide)).app (R.obj (Q.obj K)))

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev B := witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD
private abbrev i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev b := (i h₀ h₁ hA hdet D hD).base
private abbrev S := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev f := witnessStrictResidueDifferential h₀ h₁ hA hdet D hD hForm
private abbrev hB := witnessStrictExceptionalLogBasis h₀ h₁ hA hdet D hD hForm

local instance witnessFilteredResidueStrictClosed : IsClosedImmersion (i h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

abbrev witnessStrictLogF3Plus :=
  cartierLogFilteredPlus (Z := X h₀ h₁ hA hdet D hD) (I := B h₀ h₁ hA hdet D hD)
    (witnessStrictBoundaryIdeal_isInvertible h₀ h₁ hA hdet D hD) (hB h₀ h₁ hA hdet D hD hForm) 3

def witnessStrictLogFirstTwo :
    witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm ⟶
      Mumford.TwoTermHypercohomology.twoTerm (f h₀ h₁ hA hdet D hD hForm) 4 :=
  cartierLogFilteredFirstTwo _ _ 3 4 (by decide)

theorem witnessStrictLogFirstTwo_f_isIso (i : ℤ) (hi : i = 3 ∨ i = 4) :
    IsIso ((witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm).hom.f i) := by
  apply cartierLogFilteredFirstTwo_f_isIso
  exact hi

def witnessStrictLogF3ResidueTarget :
    (H (X h₀ h₁ hA hdet D hD).left.toTopCat 4).obj (witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm) ⟶
      (H (Y h₀ h₁ hA hdet D hD).left.toTopCat 5).obj (S h₀ h₁ hA hdet D hD hForm).X₃ := by
  let j := i h₀ h₁ hA hdet D hD
  let L := (X h₀ h₁ hA hdet D hD).left.toTopCat
  let M := (Y h₀ h₁ hA hdet D hD).left.toTopCat
  let P := TopCat.Sheaf.pushforward Ab j.base
  let d := f h₀ h₁ hA hdet D hD hForm
  let K := Mumford.TwoTermHypercohomology.twoTerm d 4
  let K' := P.mapCochainComplexPlus.obj K
  let he : Topology.IsClosedEmbedding j := j.isClosedEmbedding
  let a := witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm
  let e := (DerivedCategory.Plus.homologyFunctor Ab 4).mapIso (closedPushforwardHypercohomologyIso j.base he K)
  let s := shiftFourToFive M K'
  let t := shiftedTwoTermPushforward P d
  let g := eqToHom (witnessCompactResidueTwoTermSequence_X₃ h₀ h₁ hA hdet D hD hForm).symm
  exact (H L 4).map a ≫ e.inv ≫ s.inv ≫ (H M 5).map (t ≫ g)

def witnessCompactStrictResiduePlacementIso :
    (H (X h₀ h₁ hA hdet D hD).left.toTopCat 4).obj
      (Mumford.TwoTermHypercohomology.twoTerm (f h₀ h₁ hA hdet D hD hForm) 4) ≅
      (H (Y h₀ h₁ hA hdet D hD).left.toTopCat 5).obj (S h₀ h₁ hA hdet D hD hForm).X₃ := by
  let j := i h₀ h₁ hA hdet D hD
  let L := (X h₀ h₁ hA hdet D hD).left.toTopCat
  let M := (Y h₀ h₁ hA hdet D hD).left.toTopCat
  let P := TopCat.Sheaf.pushforward Ab j.base
  let d := f h₀ h₁ hA hdet D hD hForm
  let K := Mumford.TwoTermHypercohomology.twoTerm d 4
  let K' := P.mapCochainComplexPlus.obj K
  let e := (DerivedCategory.Plus.homologyFunctor Ab 4).mapIso
    (closedPushforwardHypercohomologyIso j.base j.isClosedEmbedding K)
  let s := shiftFourToFive M K'
  let t := shiftedTwoTermPushforward P d
  let : IsIso t := shiftedTwoTermPushforward_isIso P d
  let g := eqToIso (witnessCompactResidueTwoTermSequence_X₃ h₀ h₁ hA hdet D hD hForm).symm
  exact e.symm ≪≫ s.symm ≪≫ (H M 5).mapIso (asIso t ≪≫ g)

/-- The signed cochain comparison before taking global cohomology. -/
def witnessCompactStrictResidueCochainPlacementIso :
    (((TopCat.Sheaf.pushforward Ab (b h₀ h₁ hA hdet D hD)).mapCochainComplexPlus.obj
      (Mumford.TwoTermHypercohomology.twoTerm (f h₀ h₁ hA hdet D hD hForm) 4))⟦(-1 : ℤ)⟧) ≅
      (S h₀ h₁ hA hdet D hD hForm).X₃ := by
  let P := TopCat.Sheaf.pushforward Ab (b h₀ h₁ hA hdet D hD)
  let d := f h₀ h₁ hA hdet D hD hForm
  let t := shiftedTwoTermPushforward P d
  let : IsIso t := shiftedTwoTermPushforward_isIso P d
  exact asIso t ≪≫ eqToIso (witnessCompactResidueTwoTermSequence_X₃ h₀ h₁ hA hdet D hD hForm).symm

theorem witnessCompactStrictResiduePlacementIso_inv :
    (witnessCompactStrictResiduePlacementIso h₀ h₁ hA hdet D hD hForm).inv =
      (H (Y h₀ h₁ hA hdet D hD).left.toTopCat 5).map
        (witnessCompactStrictResidueCochainPlacementIso h₀ h₁ hA hdet D hD hForm).inv ≫
      (shiftFourToFive (Y h₀ h₁ hA hdet D hD).left.toTopCat
        ((TopCat.Sheaf.pushforward Ab (b h₀ h₁ hA hdet D hD)).mapCochainComplexPlus.obj
          (Mumford.TwoTermHypercohomology.twoTerm (f h₀ h₁ hA hdet D hD hForm) 4))).hom ≫
      (DerivedCategory.Plus.homologyFunctor Ab 4).map
        (closedPushforwardHypercohomologyIso (b h₀ h₁ hA hdet D hD)
          (i h₀ h₁ hA hdet D hD).isClosedEmbedding
          (Mumford.TwoTermHypercohomology.twoTerm (f h₀ h₁ hA hdet D hD hForm) 4)).hom := by
  unfold witnessCompactStrictResiduePlacementIso witnessCompactStrictResidueCochainPlacementIso
  rw [Iso.trans_inv, Iso.trans_inv, Category.assoc]
  rfl

theorem witnessStrictLogF3ResidueTarget_cancel :
    witnessStrictLogF3ResidueTarget h₀ h₁ hA hdet D hD hForm ≫
      (witnessCompactStrictResiduePlacementIso h₀ h₁ hA hdet D hD hForm).inv =
    (H (X h₀ h₁ hA hdet D hD).left.toTopCat 4).map (witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm) := by
  let L := (X h₀ h₁ hA hdet D hD).left.toTopCat
  let a := (H L 4).map (witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm)
  let e := witnessCompactStrictResiduePlacementIso h₀ h₁ hA hdet D hD hForm
  change (a ≫ e.hom) ≫ e.inv = a
  rw [Category.assoc,e.hom_inv_id,Category.comp_id]

theorem witnessStrictLogF3_exists_residue_lift
    (z : (H (X h₀ h₁ hA hdet D hD).left.toTopCat 4).obj
      (witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm)) :
    ∃ w : (H (Y h₀ h₁ hA hdet D hD).left.toTopCat 5).obj (S h₀ h₁ hA hdet D hD hForm).X₂,
      (H (Y h₀ h₁ hA hdet D hD).left.toTopCat 5).map (S h₀ h₁ hA hdet D hD hForm).g w =
        witnessStrictLogF3ResidueTarget h₀ h₁ hA hdet D hD hForm z := by
  let R := (H (Y h₀ h₁ hA hdet D hD).left.toTopCat 5).map (S h₀ h₁ hA hdet D hD hForm).g
  haveI : Epi R := witnessCompactResidue_hypercohomology5_epi h₀ h₁ hA hdet D hD hForm
  exact (AddCommGrpCat.epi_iff_surjective R).mp inferInstance _

#print axioms witnessStrictLogF3_exists_residue_lift
#print axioms witnessStrictLogF3ResidueTarget_cancel
#print axioms witnessCompactStrictResiduePlacementIso_inv

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
