import MumfordUpstream.ClosedLocallyConstantCoefficientScalar
import MumfordUpstream.SingleDegreeOrientationSquare

/-! The coefficient change between two pure support complexes is
determined, up to a nonzero scalar, on their constant lines. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open Mumford.SingleDegreeNormalization
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev q (D : TopCat.{0}) := (Mumford.RationalCoefficientSheaves.rationalSheafForget D).obj
  (LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf Q D)
private abbrev c (D : TopCat.{0}) := (sheafForget D).obj (locallyConstantSheaf D)

variable {D X : TopCat.{0}} [HasDerivedCategory (A X)] [ConnectedSpace D] (i : D ⟶ X) (hi : Topology.IsInducing i)
  (n : ℤ)

private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev S := DerivedCategory.Plus.singleFunctor (A X) n
private abbrev H := DerivedCategory.Plus.homologyFunctor (A X) n
private abbrev J := singleCohomologyIso (A X) n

include hi in
/-- The actual map between the supported complexes induces complex
coefficient inclusion times a nonzero scalar in degree n. -/
theorem supportCoefficientScalarComparison {K L : DerivedCategory.Plus (A X)}
    (a : (S (X := X) n).obj ((P i).obj (q D)) ≅ K)
    (b : (S (X := X) n).obj ((P i).obj (c D)) ≅ L)
    (g : K ⟶ L) (hg : g ≠ 0) :
    ∃ α : ℂ, α ≠ 0 ∧ a.hom ≫ g =
      (S (X := X) n).map (closedLocallyConstantCoefficientScalar i α) ≫ b.hom := by
  let U := (P i).obj (q D)
  let V := (P i).obj (c D)
  let h := H (X := X) n
  let j := J (X := X) n
  let f : U ⟶ V := j.inv.app U ≫ h.map a.hom ≫ h.map g ≫ h.map b.inv ≫ j.hom.app V
  have hf : j.inv.app U ≫ h.map a.hom ≫ h.map g = f ≫ j.inv.app V ≫ h.map b.hom := by
    let y := h.mapIso b
    change j.inv.app U ≫ h.map a.hom ≫ h.map g =
      (j.inv.app U ≫ h.map a.hom ≫ h.map g ≫ y.inv ≫ j.hom.app V) ≫ j.inv.app V ≫ y.hom
    simp only [Category.assoc,Iso.hom_inv_id_app_assoc,y.inv_hom_id,Category.comp_id]
  have hs : a.hom ≫ g = (S (X := X) n).map f ≫ b.hom := singleDegreeOrientationSquare n a b f g hf
  have hzero : f ≠ 0 := by
    intro hz
    have hh := hs
    rw [hz,(S (X := X) n).map_zero,Limits.zero_comp] at hh
    exact hg ((cancel_epi a.hom).mp (hh.trans (show a.hom ≫ (0 : K ⟶ L) = 0 from Limits.comp_zero).symm))
  obtain ⟨α,hα,hα'⟩ := closedLocallyConstantCoefficient_eq_scalar i hi f hzero
  exact ⟨α,hα,hs.trans (congrArg (fun k => (S (X := X) n).map k ≫ b.hom) hα')⟩

#print axioms supportCoefficientScalarComparison

end
end MumfordUpstream
