import OAI.AlgebraicTopology.Cohomology.Singular.StalkLocalIso
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Homology.QuasiIso

/-! A closed inclusion preserves exact sequences of module sheaves.
The proof uses the actual direct image and checks both kinds of stalks. -/

namespace Mumford.ClosedPushforwardStalk

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open TopCat.Presheaf

noncomputable section

universe u

variable {R : Type} [Ring R] {Y X : TopCat.{u}}

attribute [local instance]
  OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt.stalkModulesForget₂PreservesFilteredColimits
  OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt.stalkModulesForgetPreservesFilteredColimits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- All stalks of the actual direct image outside a closed image vanish. -/
theorem isZero_stalk_of_not_mem_range (f : Y ⟶ X)
    (hf : IsClosed (Set.range f)) (F : Y.Sheaf (ModuleCat.{u,0} R))
    (x : X) (hx : x ∉ Set.range f) :
    IsZero (((pushforward (ModuleCat.{u,0} R) f).obj F.obj).stalk x) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  let P := (pushforward (ModuleCat.{u,0} R) f).obj F.obj
  change Subsingleton (P.stalk x)
  suffices h : ∀ w : P.stalk x, w = 0 by
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  intro w
  obtain ⟨U, hxU, w, rfl⟩ := P.exists_germ_eq w
  let W : Opens X := ⟨(Set.range f)ᶜ, hf.isOpen_compl⟩
  let V := U ⊓ W
  have hxV : x ∈ V := ⟨hxU, hx⟩
  have hm : (Opens.map f).obj V = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    exact (hy.2 ⟨y, rfl⟩).elim
  let s : V ⟶ U := homOfLE inf_le_left
  let h := F.isTerminalOfEqEmpty hm
  have hid : 𝟙 (P.obj (op V)) = 0 := h.hom_ext _ _
  have hz : P.map s.op w = 0 := ConcreteCategory.congr_hom hid (P.map s.op w)
  rw [← P.germ_res_apply s x hxV w, hz, map_zero]

theorem stalkPushforward_natural (f : Y ⟶ X) (y : Y)
    {F G : Y.Presheaf (ModuleCat.{u,0} R)} (e : F ⟶ G) :
    (stalkFunctor (ModuleCat.{u,0} R) (f y)).map ((pushforward (ModuleCat.{u,0} R) f).map e) ≫
        G.stalkPushforward (ModuleCat.{u,0} R) f y =
      F.stalkPushforward (ModuleCat.{u,0} R) f y ≫ (stalkFunctor (ModuleCat.{u,0} R) y).map e := by
  apply stalk_hom_ext
  intro U hy
  rw [stalkFunctor_map_germ_assoc, stalkPushforward_germ, stalkPushforward_germ_assoc,
    stalkFunctor_map_germ, pushforward_map_app']

/-- Direct image for a closed embedding is exact as a functor on the
actual module sheaves. -/
theorem map_exact (f : Y ⟶ X) (hf : IsClosedEmbedding f)
    (S : ShortComplex (Y.Sheaf (ModuleCat.{u,0} R))) (hS : S.Exact) :
    (S.map (TopCat.Sheaf.pushforward (ModuleCat.{u,0} R) f)).Exact := by
  let M := ModuleCat.{u,0} R
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    have (F : Y.Presheaf M) : IsIso (F.stalkPushforward M f y) :=
      stalkPushforward.stalkPushforward_iso_of_isInducing M hf.isEmbedding.isInducing F y
    let F := TopCat.Sheaf.forget M Y ⋙ stalkFunctor M y
    let G := TopCat.Sheaf.forget M X ⋙ stalkFunctor M (f y)
    have iso : (S.map (TopCat.Sheaf.pushforward M f)).map G ≅ S.map F :=
      ShortComplex.isoMk
        (asIso (stalkPushforward M f S.X₁.obj y))
        (asIso (stalkPushforward M f S.X₂.obj y))
        (asIso (stalkPushforward M f S.X₃.obj y))
        (stalkPushforward_natural f y S.f.1).symm
        (stalkPushforward_natural f y S.g.1).symm
    exact ShortComplex.exact_of_iso iso.symm
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS y)
  · apply ShortComplex.exact_of_isZero_X₂
    exact isZero_stalk_of_not_mem_range f hf.isClosed_range S.X₂ x hx

/-- Closed direct image preserves the homology of complexes of sheaves. -/
theorem preservesHomology (f : Y ⟶ X) (hf : IsClosedEmbedding f) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u,0} R) f).PreservesHomology := by
  let : (TopCat.Sheaf.pushforward (ModuleCat.{u,0} R) f).Additive :=
    ⟨rfl⟩
  exact Functor.preservesHomology_of_map_exact _ (map_exact f hf)

/-- A resolution on a closed stratum remains a resolution after direct image. -/
theorem map_quasiIso (f : Y ⟶ X) (hf : IsClosedEmbedding f)
    {K L : CochainComplex (Y.Sheaf (ModuleCat.{u,0} R)) ℕ} (a : K ⟶ L) [QuasiIso a] :
    QuasiIso (((TopCat.Sheaf.pushforward (ModuleCat.{u,0} R) f).mapHomologicalComplex
      (ComplexShape.up ℕ)).map a) := by
  let : (TopCat.Sheaf.pushforward (ModuleCat.{u,0} R) f).Additive := ⟨rfl⟩
  let : (TopCat.Sheaf.pushforward (ModuleCat.{u,0} R) f).PreservesHomology :=
    preservesHomology f hf
  infer_instance

#print axioms map_exact
#print axioms map_quasiIso

end
end Mumford.ClosedPushforwardStalk
