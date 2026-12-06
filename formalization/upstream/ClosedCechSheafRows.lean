import MumfordUpstream.ClosedCechLocalSections
import OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt
import Mathlib.Topology.Sheaves.Abelian

/-! The concrete finite closed-strata Čech rows are sheaves. Their
alternating restriction complex is exact after the constant augmentation. -/

namespace Mumford.ClosedCechSheafRows

open CategoryTheory TopologicalSpace Topology Set Opposite
open Mumford.ClosedCechLocalSections

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} {I : Type} (Z : I → Set X)

/-- The actual presheaf of tuple-indexed locally constant sections. -/
def rowPresheaf (n : ℕ) : X.Presheaf (ModuleCat ℂ) where
  obj U := ModuleCat.of ℂ (Sections Z U.unop n)
  map h := ModuleCat.ofHom {
    toFun := restrict Z h.unop.le
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl

private abbrev Fibre (n : ℕ) (x : X) :=
  (t : Fin n → I) → x ∈ intersection Z t → ℂ

private def localPredicate (n : ℕ) : TopCat.LocalPredicate (Fibre Z n) where
  pred {U} f := ∀ t, IsLocallyConstant (fun y : ↥((U : Set X) ∩ intersection Z t) =>
    f ⟨y.val,y.property.1⟩ t y.property.2)
  res {U V} i f hf := by
    intro t
    let g : ↥((U : Set X) ∩ intersection Z t) → ↥((V : Set X) ∩ intersection Z t) :=
      Set.inclusion fun _ hy => ⟨i.le hy.1, hy.2⟩
    exact (hf t).comp_continuous (continuous_subtype_val.subtype_mk (p := _) _ : Continuous g)
  locality {U} f hf := by
    intro t a
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨V,hyV,i,hV⟩ := hf ⟨y.val,y.property.1⟩
    let p : Set ↥((V : Set X) ∩ intersection Z t) :=
      {z | f ⟨z.val,i.le z.property.1⟩ t z.property.2 ∈ a}
    have hp : IsOpen p := hV t a
    obtain ⟨W,hW,hpW⟩ := isOpen_induced_iff.mp hp
    let Q : Set ↥((U : Set X) ∩ intersection Z t) := Subtype.val ⁻¹' (W ∩ (V : Set X))
    refine ⟨Q, ?_, (hW.inter V.isOpen).preimage continuous_subtype_val, ?_⟩
    · intro z hz
      have hz' : (⟨z.val,hz.2,z.property.2⟩ : ↥((V : Set X) ∩ intersection Z t)) ∈
          Subtype.val ⁻¹' W := hz.1
      rw [hpW] at hz'
      exact hz'
    · have hY : (⟨y.val,hyV,y.property.2⟩ : ↥((V : Set X) ∩ intersection Z t)) ∈ p := hy
      rw [← hpW] at hY
      exact ⟨hY,hyV⟩

private def underlyingIso (n : ℕ) :
    rowPresheaf Z n ⋙ forget (ModuleCat ℂ) ≅
      TopCat.subpresheafToTypes (localPredicate Z n).toPrelocalPredicate :=
  NatIso.ofComponents
    (fun U => (Equiv.mk
      (fun f => ⟨fun x t ht => f t ⟨x.val,x.property,ht⟩, fun t => (f t).isLocallyConstant⟩)
      (fun f t => ⟨fun y => f.val ⟨y.val,y.property.1⟩ t y.property.2,f.property t⟩)
      (by intro f; funext t; apply LocallyConstant.ext; intro x; rfl)
      (by intro f; apply Subtype.ext; funext x t ht; rfl)).toIso)
    (by intro U V i; ext f; rfl)

/-- Each tuple-degree row is a sheaf, with the same actual sections. -/
def rowSheaf (n : ℕ) : X.Sheaf (ModuleCat ℂ) where
  obj := rowPresheaf Z n
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat ℂ)) (rowPresheaf Z n)).2
    exact TopCat.Presheaf.isSheaf_of_iso (underlyingIso Z n).symm
      (TopCat.subpresheafToTypes.isSheaf (localPredicate Z n))

def dPresheaf (n : ℕ) : rowPresheaf Z n ⟶ rowPresheaf Z (n + 1) where
  app U := ModuleCat.ofHom {
    toFun := δ Z n
    map_add' := by
      intro f g
      funext t
      apply LocallyConstant.ext
      intro y
      simp [δ, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c f
      funext t
      apply LocallyConstant.ext
      intro y
      simp [δ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring }
  naturality {_ _} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (restrict_δ Z i.unop.le n f).symm

def d (n : ℕ) : rowSheaf Z n ⟶ rowSheaf Z (n + 1) := ⟨dPresheaf Z n⟩

theorem d_squared (n : ℕ) : d Z n ≫ d Z (n + 1) = 0 := by
  apply (TopCat.Sheaf.forget (ModuleCat ℂ) X).map_injective
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact δ_squared Z n f

/-- The canonical row with tuple length zero is the augmentation
term. Exactness in every subsequent degree is a genuine sheaf statement. -/
theorem row_exact [Finite I] (hZ : ∀ i, IsClosed (Z i))
    (hcover : ∀ x : X, ∃ i, x ∈ Z i) (n : ℕ) :
    (ShortComplex.mk (d Z n) (d Z (n + 1)) (d_squared Z n)).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2
  intro x
  obtain ⟨i,hi⟩ := hcover x
  apply OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt.stalk_exact_of_locally_exact
    ((ShortComplex.mk (d Z n) (d Z (n + 1)) (d_squared Z n)).map
      (TopCat.Sheaf.forget (ModuleCat ℂ) X)) x
  intro U hx f hf
  obtain ⟨V,hVU,hxV,a,ha⟩ := exists_local_primitive Z hZ hx i hi n f hf
  exact ⟨V,hxV,homOfLE hVU,a,ha⟩

#print axioms row_exact

end
end Mumford.ClosedCechSheafRows
