import Mumford.CubicToricZeroPoleH1
import Mumford.CubicToricZeroPoleFrame
import Mumford.CubicToricRelaxedPole
import MumfordUpstream.ShiftedDerivedSingleCohomology
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! The last two logarithmic terms on the Newton modification,
with logarithmic poles allowed only along the exceptional boundary. -/

namespace MumfordUpstream.CubicToricZeroPoleHypercohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Mumford.Cubic.Toric
open MumfordUpstream.ShiftedDerivedSingleCohomology
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev X := witnessNewtonScheme
private abbrev J := Opens.grothendieckTopology X
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh := Sheaf J Ab
private abbrev Γ₀ : Sh ⥤ Ab := Sheaf.Γ J Ab

local instance : HasDerivedCategory.{1} Sh := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance : HasFiniteBiproducts Sh := Abelian.hasFiniteBiproducts
local instance : Γ₀.Additive := (constantSheafΓAdj J Ab).right_adjoint_additive

abbrev coefficientSheaf (k : Fin 6) : Sh :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj (zeroPoleCoefficient k)

/-- The five coefficients in the logarithmic four-wedge frame. -/
def fourTerm : Sh := ⨁ fun k : Fin 5 => coefficientSheaf (fourHeightIndex k)

/-- The coefficient of the logarithmic volume form. -/
abbrev fiveTerm : Sh := coefficientSheaf 5

private theorem derivedSections_isZero_of_sheafH (A : Sh) (q : ℕ)
    (h : IsZero ((Sheaf.functorH J q).obj A)) :
    IsZero ((Γ₀.rightDerived q).obj A) :=
  h.of_iso (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections
    (X := X.toTopCat) A q).symm.toAddCommGrpIso

private theorem zeroBiproduct {ι : Type} [Finite ι] (B : ι → Ab)
    (h : ∀ i, IsZero (B i)) : IsZero (⨁ B) := by
  have hid : 𝟙 (⨁ B) = 0 := by
    apply biproduct.hom_ext
    intro i
    exact (h i).eq_of_tgt _ _
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · change f = 0
    rw [← Category.id_comp f, hid, zero_comp]
  · change f = 0
    rw [← Category.comp_id f, hid, comp_zero]

theorem fourTerm_H2_zero : IsZero ((Γ₀.rightDerived 2).obj fourTerm) := by
  let B (k : Fin 5) := coefficientSheaf (fourHeightIndex k)
  let F := Sheaf.functorH J 2
  have h (k : Fin 5) : IsZero (F.obj (B k)) :=
    witnessToricZeroPoleCoefficient_H2_zero (fourHeightIndex k)
  apply derivedSections_isZero_of_sheafH _ _
  exact (zeroBiproduct (fun k => F.obj (B k)) h).of_iso (F.mapBiproduct B)

theorem fiveTerm_H1_zero : IsZero ((Γ₀.rightDerived 1).obj fiveTerm) :=
  derivedSections_isZero_of_sheafH _ _ (witnessToricZeroPoleCoefficient_H1_zero 5)

abbrev simplePoleCoefficientSheaf (k : Fin 5) : Sh :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj (simplePoleCoefficient k)

def simplePoleFourTerm : Sh := ⨁ simplePoleCoefficientSheaf

abbrev doublePoleFiveTerm : Sh :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj doublePoleCoefficient

theorem simplePoleFourTerm_H1_zero : IsZero ((Γ₀.rightDerived 1).obj simplePoleFourTerm) := by
  let F := Sheaf.functorH J 1
  apply derivedSections_isZero_of_sheafH _ _
  exact (zeroBiproduct (fun k => F.obj (simplePoleCoefficientSheaf k))
    witnessToricSimplePoleCoefficient_H1_zero).of_iso (F.mapBiproduct simplePoleCoefficientSheaf)

/-- Every degree-five class of the relaxed Newton complex is
represented by a global double-pole section. -/
theorem relaxedHypercohomology5_lastTerm_epi (d : simplePoleFourTerm ⟶ doublePoleFiveTerm) :
    Epi (Mumford.TwoTermHypercohomology.lastTermGlobalSectionsMap Γ₀ d 5) :=
  Mumford.TwoTermHypercohomology.lastTermGlobalSectionsMap_epi Γ₀ d 5
    (simplePoleFourTerm_H1_zero.of_iso (shiftedSingleDerivedCohomologyIso Γ₀ simplePoleFourTerm 5 1))

/-- The degree-six hypercohomology vanishes for the two coefficient
sheaves in degrees four and five, for any differential between them. -/
theorem hypercohomology6_isZero (d : fourTerm ⟶ fiveTerm) :
    IsZero ((DerivedCategory.Plus.homologyFunctor Ab 6).obj
      (Γ₀.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := Sh)).obj
        (Mumford.TwoTermHypercohomology.twoTerm d 5)))) := by
  apply Mumford.TwoTermHypercohomology.twoTerm_next_isZero Γ₀ d 5
  · exact fiveTerm_H1_zero.of_iso (shiftedSingleDerivedCohomologyIso Γ₀ fiveTerm 5 1)
  · exact fourTerm_H2_zero.of_iso (shiftedSingleDerivedCohomologyIso Γ₀ fourTerm 5 2)

/-- A termwise exact residue sequence with the Newton zero-pole complex
as its kernel is surjective on fifth hypercohomology. The target may
already include the degree shift in the residue sequence. -/
theorem hypercohomology5_residue_epi (d : fourTerm ⟶ fiveTerm)
    {L P : CochainComplex.Plus Sh}
    (i : Mumford.TwoTermHypercohomology.twoTerm d 5 ⟶ L) (r : L ⟶ P) (w : i ≫ r = 0)
    (h : ((ShortComplex.mk i r w).map (CochainComplex.Plus.ι Sh)).ShortExact) :
    Epi ((DerivedCategory.Plus.homologyFunctor Ab 5).map
      (Γ₀.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := Sh)).map r))) := by
  let Q := DerivedCategory.Plus.Q (C := Sh)
  let J := DerivedCategory.Plus.ι (C := Sh)
  let K := Mumford.TwoTermHypercohomology.twoTerm d 5
  let U := DerivedCategory.triangleOfSES h
  let e := (J.commShiftIso (1 : ℤ)).app (Q.obj K)
  let β : J.obj (Q.obj P) ⟶ (J.obj (Q.obj K))⟦(1 : ℤ)⟧ := U.mor₃
  let δ : Q.obj P ⟶ (Q.obj K)⟦(1 : ℤ)⟧ := J.preimage (β ≫ e.inv)
  let T := Triangle.mk (Q.map i) (Q.map r) δ
  have hT : T ∈ distTriang _ := by
    change J.mapTriangle.obj T ∈ distTriang (DerivedCategory Sh)
    apply isomorphic_distinguished U (DerivedCategory.triangleOfSES_distinguished h)
    refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
      rfl
    · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
      rfl
    · simp only [Iso.refl_hom,Category.id_comp]
      let S := shiftFunctor (DerivedCategory Sh) (1 : ℤ)
      change (J.map δ ≫ e.hom) ≫ S.map (𝟙 (J.obj (Q.obj K))) = β
      calc
        _ = J.map δ ≫ e.hom :=
          (congrArg (fun a => (J.map δ ≫ e.hom) ≫ a) (S.map_id _)).trans (Category.comp_id _)
        _ = (β ≫ e.inv) ≫ e.hom :=
          congrArg (fun a => a ≫ e.hom) (J.map_preimage (β ≫ e.inv))
        _ = β ≫ 𝟙 ((J ⋙ shiftFunctor (DerivedCategory Sh) (1 : ℤ)).obj (Q.obj K)) :=
          (Category.assoc _ _ _).trans (congrArg (fun a => β ≫ a) e.inv_hom_id)
        _ = β := Category.comp_id β
  let V := Γ₀.rightDerivedFunctorPlus.mapTriangle.obj T
  have hV : V ∈ distTriang _ := Γ₀.rightDerivedFunctorPlus.map_distinguished _ hT
  let H := DerivedCategory.Plus.homologyFunctor Ab 0
  exact (H.homologySequence_epi_shift_map_mor₂_iff V hV 5 6 (by decide)).mpr
    ((hypercohomology6_isZero d).eq_of_tgt _ _)

#print axioms hypercohomology6_isZero
#print axioms hypercohomology5_residue_epi
#print axioms relaxedHypercohomology5_lastTerm_epi

end
end MumfordUpstream.CubicToricZeroPoleHypercohomology
