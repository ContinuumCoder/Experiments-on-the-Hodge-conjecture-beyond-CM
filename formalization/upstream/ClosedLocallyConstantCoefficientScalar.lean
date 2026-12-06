import MumfordUpstream.LocallyConstantCoefficientAugmentation
import OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant

/-! An additive map between the rational and complex constant lines on
a connected closed support is a scalar times field inclusion. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev F := Mumford.RationalCoefficientSheaves.rationalSheafForget
private abbrev q (D : TopCat.{0}) := (F D).obj (LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf Q D)
private abbrev c (D : TopCat.{0}) := (sheafForget D).obj (locallyConstantSheaf D)

private def scalar (D : TopCat.{0}) (a : ℂ) : c D ⟶ c D :=
  ⟨{
    app U := AddCommGrpCat.ofHom {
      toFun := fun t => a • t
      map_zero' := smul_zero a
      map_add' := smul_add a }
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro t; apply LocallyConstant.ext; intro _; rfl }⟩

variable {D X : TopCat.{0}} (i : D ⟶ X)

private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev I (U : Opens X) := (Opens.map i).obj U
private abbrev QD := (P i).obj (q D)
private abbrev CD := (P i).obj (c D)
private abbrev gApp (g : QD i ⟶ CD i) (U : Opens X) :
    LocallyConstant (I i U) ℚ →+ LocallyConstant (I i U) ℂ :=
  (g.hom.app (op U)).hom

/-- The closed-support morphism whose value on a rational locally
constant section is its complexification multiplied by a fixed scalar. -/
def closedLocallyConstantCoefficientScalar (a : ℂ) : QD i ⟶ CD i :=
  (P i).map (locallyConstantCoefficientInclusion D ≫ scalar D a)

theorem closedLocallyConstantCoefficientScalar_eq (a : ℂ) :
    closedLocallyConstantCoefficientScalar i a =
      (P i).map (locallyConstantCoefficientInclusion D ≫ locallyConstantComplexScalar D a) := by
  have h : scalar D a = locallyConstantComplexScalar D a := by
    apply (TopCat.Sheaf.forget Ab D).map_injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro t
    exact (ComplexCochainScalar.complexLocallyConstantScalar_apply D a U t).symm
  rw [closedLocallyConstantCoefficientScalar,h]

private theorem naturalEvaluation (g : QD i ⟶ CD i) {U V : Opens X} (h : U ⟶ V)
    (s : LocallyConstant (I i V) ℚ) (x : I i U) :
    gApp i g U (LocallyConstant.comap ((Opens.toTopCat D).map ((Opens.map i).map h)).hom s) x =
      gApp i g V s ⟨x.val, (leOfHom ((Opens.map i).map h)) x.property⟩ := by
  have hh := ConcreteCategory.congr_hom (g.hom.naturality h.op) s
  exact congrArg (fun t : LocallyConstant (I i U) ℂ => t x) hh

private theorem constantEvaluation [ConnectedSpace D] (g : QD i ⟶ CD i) :
    ∃ a : ℂ, ∀ (U : Opens X) (r : ℚ) (x : I i U),
      gApp i g U (LocallyConstant.const (I i U) r) x = a * (r : ℂ) := by
  let U := (⊤ : Opens X)
  let y : I i U := ⟨Classical.choice (inferInstance : Nonempty D),by trivial⟩
  let b : ℚ →ₗ[ℚ] LocallyConstant (I i U) ℂ :=
    AddMonoidHom.toRatLinearMap
      (((g.hom.app (op U)).hom).comp (LocallyConstant.constₗ (X := I i U) ℚ).toAddMonoidHom)
  let a := b 1 y
  let h := TopCat.homeoOfIso (Opens.inclusionTopIso D)
  let : PreconnectedSpace (I i U) := by
    change PreconnectedSpace (⊤ : Opens D)
    exact ⟨(Set.range_eq_univ.mpr h.symm.surjective) ▸ isPreconnected_range h.symm.continuous⟩
  have hc : b 1 = LocallyConstant.const (I i U) a := LocallyConstant.eq_const (b 1) y
  refine ⟨a,fun V r x => ?_⟩
  let f : V ⟶ U := homOfLE le_top
  let x' : I i U := ⟨x.val,(leOfHom ((Opens.map i).map f)) x.property⟩
  have hV := naturalEvaluation i g f (LocallyConstant.const (I i U) r) x
  change _ = b r x' at hV
  change _ = a * (r : ℂ)
  calc
    _ = b r x' := hV
    _ = (r • b 1) x' := congrArg (fun t : LocallyConstant (I i U) ℂ => t x')
      (by simpa only [smul_eq_mul,mul_one] using b.map_smul r (1 : ℚ))
    _ = a * (r : ℂ) := by rw [hc]; simp [Algebra.smul_def,mul_comm]

/-- Connectedness makes a morphism of the two pushed-forward coefficient
lines scalar. The scalar is nonzero if the original arrow is nonzero. -/
theorem closedLocallyConstantCoefficient_eq_scalar [ConnectedSpace D]
    (hi : Topology.IsInducing i) (g : QD i ⟶ CD i) (hg : g ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ g = closedLocallyConstantCoefficientScalar i a := by
  obtain ⟨a,ha⟩ := constantEvaluation i g
  have h : g = closedLocallyConstantCoefficientScalar i a := by
    apply (TopCat.Sheaf.forget Ab X).map_injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply LocallyConstant.ext
    intro x
    let t : LocallyConstant (I i U.unop) ℚ := s
    obtain ⟨V,hVU,hxV,hV⟩ := locallyConstant_exists_constant_neighborhood (I i U.unop) t x
    obtain ⟨W,hW,hWV⟩ := hi.isOpen_iff.mp V.isOpen
    let W₀ : Opens X := ⟨W,hW⟩ ⊓ U.unop
    let l : W₀ ⟶ U.unop := homOfLE inf_le_right
    have hW₀ : I i W₀ = V := by
      ext z
      change (i z ∈ W ∧ z ∈ I i U.unop) ↔ z ∈ V
      rw [show i z ∈ W ↔ z ∈ V from (Set.ext_iff.mp hWV.symm z).symm]
      exact ⟨fun hz => hz.1,fun hz => ⟨hz,hVU hz⟩⟩
    let x₀ : I i W₀ := ⟨x.val,hW₀.symm ▸ hxV⟩
    let s₀ := LocallyConstant.comap ((Opens.toTopCat D).map ((Opens.map i).map l)).hom t
    have hs₀ : s₀ = LocallyConstant.const (I i W₀) (t x) := by
      apply LocallyConstant.ext
      intro z
      exact hV ⟨z.val,hW₀ ▸ z.property⟩
    have h₀ := naturalEvaluation i g l t x₀
    change gApp i g U.unop t x = a * (t x : ℂ)
    change gApp i g W₀ s₀ x₀ = gApp i g U.unop t x at h₀
    rw [hs₀,ha] at h₀
    exact h₀.symm
  refine ⟨a,fun ha₀ => hg ?_,h⟩
  rw [h,ha₀]
  have hz : scalar D 0 = 0 := by
    apply (TopCat.Sheaf.forget Ab D).map_injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro t
    let t' : LocallyConstant U.unop ℂ := t
    change (0 : ℂ) • t' = (0 : LocallyConstant U.unop ℂ)
    exact zero_smul ℂ _
  simp only [closedLocallyConstantCoefficientScalar,hz,CategoryTheory.Limits.comp_zero,Functor.map_zero]

#print axioms closedLocallyConstantCoefficient_eq_scalar

end
end MumfordUpstream
