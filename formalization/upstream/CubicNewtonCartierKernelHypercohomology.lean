import MumfordUpstream.CubicNewtonCartierFourVanishing
import MumfordUpstream.CubicToricZeroPoleHypercohomology

/-! The kernel in the actual Newton logarithmic residue sequence has
vanishing sixth hypercohomology. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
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
private abbrev L (q : ℕ) : Sh := (SheafOfModules.toSheaf X.ringCatSheaf).obj (newtonExceptionalLogForms q)

local instance newtonKernelDerivedSh : HasDerivedCategory.{1} Sh := HasDerivedCategory.standard _
local instance newtonKernelDerivedAb : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance newtonKernelFiniteBiproducts : HasFiniteBiproducts Sh := Abelian.hasFiniteBiproducts
local instance newtonKernelGlobalSectionsAdditive : Γ₀.Additive :=
  (constantSheafΓAdj J Ab).right_adjoint_additive

private theorem actualCartierDerived_isZero_of_H (F : Sh) (q : ℕ)
    (h : IsZero ((Sheaf.functorH J q).obj F)) : IsZero ((Γ₀.rightDerived q).obj F) :=
  h.of_iso (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections
    (X := X.toTopCat) F q).symm.toAddCommGrpIso

/-- Degree-six hypercohomology of the actual zero-pole logarithmic
kernel vanishes for its two actual terms and any differential. -/
theorem newtonCartierKernelHypercohomology6_isZero (d : L 4 ⟶ L 5) :
    IsZero ((DerivedCategory.Plus.homologyFunctor Ab 6).obj
      (Γ₀.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := Sh)).obj
        (Mumford.TwoTermHypercohomology.twoTerm d 5)))) := by
  apply Mumford.TwoTermHypercohomology.twoTerm_next_isZero Γ₀ d 5
  · exact (actualCartierDerived_isZero_of_H (L 5) 1 newtonCartierTop_H1_zero).of_iso
      (shiftedSingleDerivedCohomologyIso Γ₀ (L 5) 5 1)
  · exact (actualCartierDerived_isZero_of_H (L 4) 2 newtonCartierFour_H2_zero).of_iso
      (shiftedSingleDerivedCohomologyIso Γ₀ (L 4) 5 2)

/-- A short exact residue sequence with this actual kernel is
surjective on fifth hypercohomology. -/
theorem newtonCartierKernelHypercohomology5_residue_epi (d : L 4 ⟶ L 5)
    {C P : CochainComplex.Plus Sh}
    (i : Mumford.TwoTermHypercohomology.twoTerm d 5 ⟶ C) (r : C ⟶ P) (w : i ≫ r = 0)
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
    ((newtonCartierKernelHypercohomology6_isZero d).eq_of_tgt _ _)

#print axioms newtonCartierKernelHypercohomology6_isZero
#print axioms newtonCartierKernelHypercohomology5_residue_epi

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
