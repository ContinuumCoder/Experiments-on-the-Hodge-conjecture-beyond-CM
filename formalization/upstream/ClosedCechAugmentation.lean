import MumfordUpstream.ClosedCechSheafRows

/-! The initial term of the closed Čech rows is the actual constant sheaf.
The augmentation is the restriction of a locally constant function to
each member of the covering. -/

namespace Mumford.ClosedCechAugmentation

open CategoryTheory TopologicalSpace Topology Set Opposite
open Mumford.ClosedCechLocalSections Mumford.ClosedCechSheafRows
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {I : Type} (Z : I → Set X)

private def sectionEquiv (U : Opens X) : Sections Z U 0 ≃ₗ[ℂ] LocallyConstant U ℂ where
  toFun f := ⟨fun x => f Fin.elim0 ⟨x.val,x.property,mem_iInter.mpr fun j => Fin.elim0 j⟩,
    (f Fin.elim0).isLocallyConstant.comp_continuous
      (continuous_subtype_val.subtype_mk _)⟩
  invFun f t := ⟨fun y => f ⟨y.val,y.property.1⟩,
    f.isLocallyConstant.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
  left_inv f := by
    funext t
    obtain rfl : t = Fin.elim0 := Subsingleton.elim _ _
    apply LocallyConstant.ext
    intro y
    rfl
  right_inv f := by
    apply LocallyConstant.ext
    intro y
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tuple length zero has precisely one section for each locally constant
function on the ambient open. This identification commutes with restriction. -/
def zeroRowPresheafIso :
    rowPresheaf Z 0 ≅ locallyConstantPresheaf X :=
  NatIso.ofComponents (fun U => (sectionEquiv Z U.unop).toModuleIso) (by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply LocallyConstant.ext
    intro y
    rfl)

theorem augmentation_injective (hcover : ∀ x : X, ∃ i, x ∈ Z i)
    {U : Opens X} : Function.Injective (δ Z (U := U) 0) := by
  intro f g he
  funext t
  apply LocallyConstant.ext
  intro y
  obtain ⟨i,hi⟩ := hcover y.val
  let s : Fin 1 → I := fun _ => i
  let x : ↥((U : Set X) ∩ intersection Z s) := ⟨y.val,y.property.1,mem_iInter.mpr fun _ => hi⟩
  have h := congrArg (fun q : Sections Z U 1 => q s x) he
  simp only [δ, ClosedCechLocalSections.sum_apply, zsmul_apply, comap_apply] at h
  have hsum (a : Fin (0 + 1) → ℂ) : (∑ k, a k) = a 0 := Fin.sum_univ_one a
  rw [hsum, hsum] at h
  simp only [Fin.val_zero, pow_zero, one_zsmul] at h
  have ht : s ∘ (0 : Fin 1).succAbove = t := Subsingleton.elim _ _
  obtain rfl := ht
  exact h

#print axioms zeroRowPresheafIso
#print axioms augmentation_injective

end
end Mumford.ClosedCechAugmentation
