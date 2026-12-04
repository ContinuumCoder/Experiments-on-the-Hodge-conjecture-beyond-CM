import MumfordUpstream.RestrictedRationalSections
import Mumford.FiniteDirectImage

/-! # The constant direct image of an actual covering is a rational local system -/

namespace MumfordUpstream.FiniteCoverLocalSystem

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open Mumford.ConstantModuleAcyclic
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

private abbrev locallyConstantImage {E X : TopCat.{0}} (f : E ⟶ X) : X.Presheaf Coeff :=
  ((rationalSheafPushforward f).obj (coefficientLocallyConstantSheaf Q E)).obj

private def inChart {E X : TopCat.{0}} (f : E ⟶ X) {C U : Opens X} (h : U ≤ C) :
    C((Opens.map f).obj U, (Opens.map f).obj C) :=
  ⟨fun y => ⟨y.val, h y.property⟩, continuous_subtype_val.subtype_mk _⟩

private theorem restrictionBijectiveInChart {E X : TopCat.{0}} (f : E ⟶ X) {I : Type}
    [TopologicalSpace I] [DiscreteTopology I] {C U W : Opens X} (hUC : U ≤ C) (hWU : W ≤ U)
    (e : ((Opens.map f).obj C) ≃ₜ C × I) (he : ∀ y, (e y).1.val = f y.val)
    [PreconnectedSpace U] [PreconnectedSpace W] (x : X) (hxW : x ∈ W) :
    Function.Bijective ((locallyConstantImage f).map (homOfLE hWU).op).hom := by
  let B := Opens.map f
  let ιW : C(B.obj W, B.obj U) := inChart f hWU
  let label (V : Opens X) (hVC : V ≤ C) : C(B.obj V, I) :=
    ⟨fun y => (e (inChart f hVC y)).2, (continuous_snd.comp e.continuous).comp (inChart f hVC).continuous⟩
  have hlabel (v : B.obj W) : label U hUC (ιW v) = label W (hWU.trans hUC) v := rfl
  have hback (v : C × I) : f (e.symm v).val = v.1.val := (he (e.symm v)).symm.trans (by simp)
  let slice (V : Opens X) (hVC : V ≤ C) (i : I) : C(V, B.obj V) :=
    { toFun := fun y => ⟨(e.symm (⟨y.val, hVC y.property⟩, i)).val,
        show f (e.symm (⟨y.val, hVC y.property⟩, i)).val ∈ V from
          (hback (⟨y.val, hVC y.property⟩, i)).symm ▸ y.property⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (e.symm.continuous.comp
          ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)) }
  have hslice (V : Opens X) (hVC : V ≤ C) (i : I) (y : V) : label V hVC (slice V hVC i y) = i := by
    change (e (e.symm (⟨y.val, hVC y.property⟩, i))).2 = i
    rw [e.apply_symm_apply]
  have hs (V : Opens X) (hVC : V ≤ C) (v : B.obj V) :
      slice V hVC (label V hVC v) ⟨f v.val, v.property⟩ = v := by
    apply Subtype.ext
    let z := inChart f hVC v
    have ht : (⟨f v.val, hVC v.property⟩ : C) = (e z).1 := Subtype.ext (he z).symm
    change (e.symm (⟨f v.val, hVC v.property⟩, (e z).2)).val = v.val
    rw [ht, Prod.eta, e.symm_apply_apply]
    rfl
  have hcmp (i : I) : ιW (slice W (hWU.trans hUC) i ⟨x, hxW⟩) =
      slice U hUC i ⟨x, hWU hxW⟩ := rfl
  change Function.Bijective (LocallyConstant.comap ιW : LocallyConstant (B.obj U) ℚ → LocallyConstant (B.obj W) ℚ)
  constructor
  · intro a b heq
    apply LocallyConstant.ext
    intro v
    let i := label U hUC v
    let u : U := ⟨f v.val, v.property⟩
    let x' : U := ⟨x, hWU hxW⟩
    let α := LocallyConstant.comap (slice U hUC i) a
    let β := LocallyConstant.comap (slice U hUC i) b
    have hm : α x' = β x' := by
      have hw := congrArg (fun g : LocallyConstant (B.obj W) ℚ => g (slice W (hWU.trans hUC) i ⟨x, hxW⟩)) heq
      change a (ιW (slice W (hWU.trans hUC) i ⟨x, hxW⟩)) = b (ιW (slice W (hWU.trans hUC) i ⟨x, hxW⟩)) at hw
      rw [hcmp] at hw
      exact hw
    have hα := congrArg (fun v : LocallyConstant U ℚ => v u) (α.eq_const x')
    have hβ := congrArg (fun v : LocallyConstant U ℚ => v u) (β.eq_const x')
    have h := hα.trans (hm.trans hβ.symm)
    change a (slice U hUC i u) = b (slice U hUC i u) at h
    rwa [hs U hUC v] at h
  · intro b
    let t (i : I) : ℚ := b (slice W (hWU.trans hUC) i ⟨x, hxW⟩)
    let a : LocallyConstant (B.obj U) ℚ := ⟨t ∘ label U hUC,
      ((IsLocallyConstant.iff_continuous _).2 (label U hUC).continuous).comp t⟩
    refine ⟨a, LocallyConstant.ext ?_⟩
    intro v
    let i := label W (hWU.trans hUC) v
    let β := LocallyConstant.comap (slice W (hWU.trans hUC) i) b
    have h := congrArg (fun g : LocallyConstant W ℚ => g ⟨f v.val, v.property⟩) (β.eq_const ⟨x, hxW⟩)
    change b (slice W (hWU.trans hUC) i ⟨f v.val, v.property⟩) = t i at h
    rw [hs W (hWU.trans hUC) v] at h
    exact (congrArg t (hlabel v)).trans h.symm

/-- The actual (unshifted) rational constant sheaf of a covering, pushed
to a locally connected base, is a local system. -/
theorem pushforwardConstant_hasLocalGermBasis {E X : TopCat.{0}} [LocallyConnectedSpace X]
    (f : E ⟶ X) (hf : IsCoveringMap f) :
    HasLocalGermBasis ((rationalSheafPushforward f).obj (constantRationalSheaf E)) := by
  let P : X.Presheaf Coeff := ((rationalSheafPushforward f).obj (constantRationalSheaf E)).obj
  let Q' := locallyConstantImage f
  let t : P ≅ Q' := (sheafToPresheaf (Opens.grothendieckTopology X) Coeff).mapIso
    ((rationalSheafPushforward f).mapIso (constantModuleIso E Q))
  intro x V hxV
  obtain ⟨hI, C₀, hxC, hC, _, e, he⟩ := hf x
  let I := f ⁻¹' ({x} : Set X)
  let : DiscreteTopology I := hI
  let C : Opens X := ⟨C₀, hC⟩
  let U : Opens X := ⟨connectedComponentIn ((C ⊓ V : Opens X) : Set X) x,
    (C ⊓ V : Opens X).isOpen.connectedComponentIn⟩
  have hu : U ≤ C ⊓ V := connectedComponentIn_subset _ _
  have hUC : U ≤ C := hu.trans inf_le_left
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  refine ⟨U, mem_connectedComponentIn ⟨hxC, hxV⟩, hu.trans inf_le_right, fun y hy => ?_⟩
  have hQ : IsIso (Q'.germ U y hy) := StalkRestrictionIso.germ_isIso_of_cofinal_restrictions Q' y U hy (fun L hyL => by
    let W : Opens X := ⟨connectedComponentIn ((U ⊓ L : Opens X) : Set X) y,
      (U ⊓ L : Opens X).isOpen.connectedComponentIn⟩
    have hw : W ≤ U ⊓ L := connectedComponentIn_subset _ _
    have hyW : y ∈ W := mem_connectedComponentIn ⟨hy, hyL⟩
    let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    refine ⟨W, hyW, hw.trans inf_le_left, hw.trans inf_le_right, (ConcreteCategory.isIso_iff_bijective _).2 ?_⟩
    exact restrictionBijectiveInChart f hUC (hw.trans inf_le_left) (I := I) e he y hyW)
  let S := TopCat.Presheaf.stalkFunctor Coeff y
  have hn : P.germ U y hy ≫ S.map t.hom = t.hom.app (op U) ≫ Q'.germ U y hy :=
    TopCat.Presheaf.stalkFunctor_map_germ U y hy t.hom
  have hi : IsIso (t.hom.app (op U) ≫ Q'.germ U y hy) := inferInstance
  rw [← hn] at hi
  let : IsIso (P.germ U y hy) := (isIso_comp_right_iff (P.germ U y hy) (S.map t.hom)).mp hi
  exact ConcreteCategory.bijective_of_isIso _

#print axioms pushforwardConstant_hasLocalGermBasis

end

end MumfordUpstream.FiniteCoverLocalSystem
