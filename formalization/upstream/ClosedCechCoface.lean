import MumfordUpstream.ClosedCechSheafRows

/-! The alternating differential on closed Čech rows is a signed sum of
the actual restrictions indexed by deletion of a coordinate. -/

namespace Mumford.ClosedCechCoface

open CategoryTheory Opposite Set TopologicalSpace
open Mumford.ClosedCechLocalSections Mumford.ClosedCechSheafRows

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} {I : Type} (Z : I → Set X)

def cofaceInclusion {m n : ℕ} (g : Fin m → Fin n) (t : Fin n → I) (U : Opens X) :
    C(↥((U : Set X) ∩ intersection Z t),↥((U : Set X) ∩ intersection Z (t ∘ g))) :=
  ⟨Set.inclusion (fun _ hx => ⟨hx.1,mem_iInter.mpr fun j => mem_iInter.mp hx.2 (g j)⟩),
    continuous_subtype_val.subtype_mk _⟩

def cofaceSection {m n : ℕ} (g : Fin m → Fin n) (U : Opens X) (a : Sections Z U m) :
    Sections Z U n := fun t => (a (t ∘ g)).comap (cofaceInclusion Z g t U)

def coface {m n : ℕ} (g : Fin m → Fin n) : rowSheaf Z m ⟶ rowSheaf Z n where
  hom :=
    { app := fun U => ModuleCat.ofHom {
        toFun := cofaceSection Z g U.unop
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      naturality := by
        intro U V h
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        funext t
        apply LocallyConstant.ext
        intro x
        rfl }

theorem differential_eq_sum (n : ℕ) :
    d Z n = ∑ k : Fin (n+1), (-1 : ℤ)^k.val • coface Z k.succAbove := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let F := TopCat.Sheaf.forget (ModuleCat ℂ) X ⋙
    (CategoryTheory.evaluation (Opens X)ᵒᵖ (ModuleCat ℂ)).obj U
  let : F.Additive := ⟨rfl⟩
  change F.map (d Z n) = F.map (∑ k : Fin (n+1), (-1 : ℤ)^k.val • coface Z k.succAbove)
  rw [Functor.map_sum]
  simp only [Functor.map_zsmul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply]
  change δ Z n a = ∑ k : Fin (n+1), ((-1 : ℤ)^k.val) • cofaceSection Z k.succAbove U.unop a
  funext t
  apply LocallyConstant.ext
  intro x
  simp only [δ,Finset.sum_apply,ClosedCechLocalSections.sum_apply,Pi.smul_apply,zsmul_apply]
  rfl

#print axioms differential_eq_sum

end
end Mumford.ClosedCechCoface
