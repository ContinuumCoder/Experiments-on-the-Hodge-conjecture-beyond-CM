import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import OAI.Algebra.Homology.DerivedCategoryMapOf

/-! The connecting arrow of a short exact sequence has the positive
complement inclusion under the actual shifted-kernel cone comparison. -/

namespace MumfordUpstream.DerivedSESPositiveCone

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex CochainComplex.mappingCone
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

private abbrev Q := DerivedCategory.Q (C := C)
private abbrev q := HomotopyCategory.quotient C (.up ℤ)

private theorem derivedMap_eq_of_homotopy {K L : CochainComplex C ℤ} {f g : K ⟶ L}
    (h : Homotopy f g) : Q.map f = Q.map g := by
  let e := DerivedCategory.quotientCompQhIso C
  apply (cancel_epi (e.hom.app K)).mp
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality,
    ← DerivedCategory.quotientCompQhIso_hom_naturality]
  exact congrArg (fun t => DerivedCategory.Qh.map t ≫ e.hom.app L)
    (HomotopyCategory.eq_of_homotopy _ _ h)

theorem derivedSESConnecting_toPositiveCone (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact) :
    DerivedCategory.triangleOfSESδ hS ≫ ((Q (C := C)).commShiftIso (1 : ℤ)).inv.app S.X₁ ≫
      Q.map (shiftedLiftShortComplex S) = Q.map (inr S.g) := by
  let r := descShortComplex S
  let e := (rotateHomotopyEquiv S.f).hom
  let h := mappingCone.map (inr S.f) S.g (𝟙 S.X₂) r (by simp [r])
  have hr : IsIso (Q.map r) := by
    let : QuasiIso r := quasiIso_descShortComplex hS
    infer_instance
  let : IsIso (Q.map r) := hr
  apply (cancel_epi (Q.map r)).mp
  rw [← Category.assoc,DerivedCategory.descShortComplex_triangleOfSESδ]
  simp only [Category.assoc,Iso.hom_inv_id_app_assoc]
  change Q.map (triangle S.f).mor₃ ≫ Q.map (e ≫ h) = Q.map r ≫ Q.map (inr S.g)
  have he : Q.map ((triangle S.f).mor₃ ≫ e) = Q.map (inr (inr S.f)) :=
    derivedMap_eq_of_homotopy (rotateHomotopyEquivComm₂Homotopy S.f)
  have hh : inr (inr S.f) ≫ h = r ≫ inr S.g :=
    (triangleMap (inr S.f) S.g (𝟙 S.X₂) r (by simp [r])).comm₂
  rw [Q.map_comp, ← Q.map_comp_assoc,he, ← Q.map_comp,hh,Q.map_comp]

#print axioms derivedSESConnecting_toPositiveCone

end
end MumfordUpstream.DerivedSESPositiveCone
