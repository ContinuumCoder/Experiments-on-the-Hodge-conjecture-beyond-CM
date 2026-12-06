import MumfordUpstream.LocallyConstantCoefficientAugmentation
import OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant

/-! An additive endomorphism of the complex coefficient line which
commutes with complex scalars is multiplication by one scalar. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev c (D : TopCat.{0}) := (sheafForget D).obj (locallyConstantSheaf D)

variable {D X : TopCat.{0}} (i : D ⟶ X)

private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev I (U : Opens X) := (Opens.map i).obj U
private abbrev C := (P i).obj (c D)
private abbrev gApp (g : C i ⟶ C i) (U : Opens X) :
    LocallyConstant (I i U) ℂ →+ LocallyConstant (I i U) ℂ :=
  (g.hom.app (op U)).hom
private abbrev s (a : ℂ) := (P i).map (locallyConstantComplexScalar D a)

private theorem s_apply (a : ℂ) (U : Opens X) (v : LocallyConstant (I i U) ℂ) :
    gApp i (s i a) U v = a • v := rfl

private theorem naturalEvaluation (g : C i ⟶ C i) {U V : Opens X} (h : U ⟶ V)
    (s₀ : LocallyConstant (I i V) ℂ) (x : I i U) :
    gApp i g U (LocallyConstant.comap ((Opens.toTopCat D).map ((Opens.map i).map h)).hom s₀) x =
      gApp i g V s₀ ⟨x.val, (leOfHom ((Opens.map i).map h)) x.property⟩ := by
  have hh := ConcreteCategory.congr_hom (g.hom.naturality h.op) s₀
  exact congrArg (fun t : LocallyConstant (I i U) ℂ => t x) hh

private theorem constantEval [ConnectedSpace D] (g : C i ⟶ C i)
    (hLinear : ∀ a : ℂ, s i a ≫ g = g ≫ s i a) :
    ∃ a : ℂ, ∀ (U : Opens X) (r : ℂ) (x : I i U),
      gApp i g U (LocallyConstant.const (I i U) r) x = a * r := by
  let U := (⊤ : Opens X)
  let y : I i U := ⟨Classical.choice (inferInstance : Nonempty D),by trivial⟩
  let v : LocallyConstant (I i U) ℂ := LocallyConstant.const (I i U) 1
  let a := gApp i g U v y
  let h := TopCat.homeoOfIso (Opens.inclusionTopIso D)
  let : PreconnectedSpace (I i U) := by
    change PreconnectedSpace (⊤ : Opens D)
    exact ⟨(Set.range_eq_univ.mpr h.symm.surjective) ▸ isPreconnected_range h.symm.continuous⟩
  have hc : gApp i g U v = LocallyConstant.const (I i U) a := LocallyConstant.eq_const _ y
  refine ⟨a,fun V r x => ?_⟩
  let f : V ⟶ U := homOfLE le_top
  let x' : I i U := ⟨x.val,(leOfHom ((Opens.map i).map f)) x.property⟩
  have he : LocallyConstant.const (I i U) r = r • v := by
    apply LocallyConstant.ext
    intro z
    change r = r * 1
    exact (mul_one r).symm
  have hV := naturalEvaluation i g f (LocallyConstant.const (I i U) r) x
  change _ = gApp i g U (LocallyConstant.const (I i U) r) x' at hV
  have hs := ConcreteCategory.congr_hom (C := Ab) (congrArg (fun m => m.hom.app (op U)) (hLinear r)) v
  change gApp i g U (gApp i (s i r) U v) = gApp i (s i r) U (gApp i g U v) at hs
  rw [s_apply,s_apply] at hs
  calc
    _ = gApp i g U (LocallyConstant.const (I i U) r) x' := hV
    _ = (r • gApp i g U v) x' := congrArg (fun z : LocallyConstant (I i U) ℂ => z x')
      ((congrArg (gApp i g U) he).trans hs)
    _ = a * r := by rw [hc]; exact mul_comm _ _

theorem closedComplexConstant_eq_scalar [ConnectedSpace D] (hi : Topology.IsInducing i)
    (g : C i ⟶ C i) (hg : g ≠ 0)
    (hLinear : ∀ a : ℂ, s i a ≫ g = g ≫ s i a) :
    ∃ a : ℂ, a ≠ 0 ∧ g = s i a := by
  obtain ⟨a,ha⟩ := constantEval i g hLinear
  have h : g = s i a := by
    apply (TopCat.Sheaf.forget Ab X).map_injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro t
    apply LocallyConstant.ext
    intro x
    let u : LocallyConstant (I i U.unop) ℂ := t
    obtain ⟨V,hVU,hxV,hV⟩ := locallyConstant_exists_constant_neighborhood (I i U.unop) u x
    obtain ⟨W,hW,hWV⟩ := hi.isOpen_iff.mp V.isOpen
    let W₀ : Opens X := ⟨W,hW⟩ ⊓ U.unop
    let l : W₀ ⟶ U.unop := homOfLE inf_le_right
    have hW₀ : I i W₀ = V := by
      ext z
      change (i z ∈ W ∧ z ∈ I i U.unop) ↔ z ∈ V
      rw [show i z ∈ W ↔ z ∈ V from (Set.ext_iff.mp hWV.symm z).symm]
      exact ⟨fun hz => hz.1,fun hz => ⟨hz,hVU hz⟩⟩
    let x₀ : I i W₀ := ⟨x.val,hW₀.symm ▸ hxV⟩
    let s₀ := LocallyConstant.comap ((Opens.toTopCat D).map ((Opens.map i).map l)).hom u
    have hs₀ : s₀ = LocallyConstant.const (I i W₀) (u x) := by
      apply LocallyConstant.ext
      intro z
      exact hV ⟨z.val,hW₀ ▸ z.property⟩
    have h₀ := naturalEvaluation i g l u x₀
    change gApp i g U.unop u x = a * (u x)
    change gApp i g W₀ s₀ x₀ = gApp i g U.unop u x at h₀
    rw [hs₀,ha] at h₀
    exact h₀.symm
  refine ⟨a,fun ha₀ => hg ?_,h⟩
  rw [h,ha₀]
  apply (TopCat.Sheaf.forget Ab X).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro t
  change gApp i (s i 0) U.unop t = (0 : LocallyConstant (I i U.unop) ℂ)
  rw [s_apply,zero_smul]

#print axioms closedComplexConstant_eq_scalar

end
end MumfordUpstream
