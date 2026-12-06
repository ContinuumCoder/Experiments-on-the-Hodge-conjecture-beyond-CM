import Mumford.DeligneIntersectionBoundary
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

namespace Mumford.SheafMorphismFromStalks

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex

noncomputable section

variable {X : TopCat.{0}} {F G : RationalSheaves X}

private abbrev ST (x : X) := rationalStalkFunctor x

/-- The proposed stalk maps carry every section locally to the germs
of a section of the target sheaf. -/
def LocallySection (a : ∀ x : X, (ST x).obj F →ₗ[ℚ] (ST x).obj G) : Prop :=
  ∀ (U : Opens X) (v : F.obj.obj (op U)) (x : X) (_hx : x ∈ U),
    ∃ (W : Opens X) (_hxW : x ∈ W) (hWU : W ≤ U) (w : G.obj.obj (op W)),
      ∀ y (hy : y ∈ W), germ G.obj W y hy w = a y (germ F.obj U y (hWU hy) v)

private theorem exists_section (a : ∀ x : X, (ST x).obj F →ₗ[ℚ] (ST x).obj G)
    (h : LocallySection a) (U : Opens X) (v : F.obj.obj (op U)) :
    ∃ w : G.obj.obj (op U), ∀ x (hx : x ∈ U),
      germ G.obj U x hx w = a x (germ F.obj U x hx v) := by
  have hm (x : U) := h U v x.val x.property
  choose W hxW hWU w hw using hm
  let r (x : U) : W x ⟶ U := homOfLE (hWU x)
  have hcov : U ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hxW ⟨x,hx⟩⟩
  have hc : TopCat.Presheaf.IsCompatible G.obj W w := by
    intro x y
    apply TopCat.Presheaf.section_ext G
    intro z hz
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      hw x z hz.1, hw y z hz.2]
  obtain ⟨w₀, hw₀,_⟩ := G.existsUnique_gluing' W U r hcov w hc
  refine ⟨w₀,fun x hx => ?_⟩
  let x₀ : U := ⟨x,hx⟩
  have he := hw x₀ x (hxW x₀)
  rw [← hw₀ x₀,TopCat.Presheaf.germ_res_apply] at he
  exact he

/-- A family of linear maps on the actual stalks gives a sheaf morphism
when it locally carries germs of sections to germs of sections. -/
theorem exists_sheafMorphism (a : ∀ x : X, (ST x).obj F →ₗ[ℚ] (ST x).obj G)
    (h : LocallySection a) :
    ∃ f : F ⟶ G, ∀ x, ((ST x).map f).hom = a x := by
  classical
  let lift (U : Opens X) (v : F.obj.obj (op U)) := (exists_section a h U v).choose
  have hl (U : Opens X) (v : F.obj.obj (op U)) (x : X) (hx : x ∈ U) :
      germ G.obj U x hx (lift U v) = a x (germ F.obj U x hx v) :=
    (exists_section a h U v).choose_spec x hx
  let τ (U : Opens X) : F.obj.obj (op U) ⟶ G.obj.obj (op U) :=
    ConcreteCategory.ofHom {
      toFun := lift U
      map_add' := fun x y => TopCat.Presheaf.section_ext G U _ _ (fun z hz => by
        simp only [hl, map_add]
        exact (a z).map_add _ _)
      map_smul' := fun c x => TopCat.Presheaf.section_ext G U _ _ (fun z hz => by
        simp only [hl, map_smul, RingHom.id_apply]
        exact (a z).map_smul c _)  }
  let f : F ⟶ G := ⟨{
    app := fun U => τ U.unop
    naturality := by
      intro U V p
      apply ConcreteCategory.hom_ext
      intro v
      apply TopCat.Presheaf.section_ext G V.unop
      intro x hx
      change germ G.obj V.unop x hx (lift V.unop (F.obj.map p v)) =
        germ G.obj V.unop x hx (G.obj.map p (lift U.unop v))
      have hF : germ F.obj V.unop x hx (F.obj.map p v) =
          germ F.obj U.unop x (p.unop.le hx) v :=
        TopCat.Presheaf.germ_res_apply F.obj p.unop x hx v
      have hG : germ G.obj V.unop x hx (G.obj.map p (lift U.unop v)) =
          germ G.obj U.unop x (p.unop.le hx) (lift U.unop v) :=
        TopCat.Presheaf.germ_res_apply G.obj p.unop x hx (lift U.unop v)
      rw [hl, hF, hG, hl] }⟩
  refine ⟨f,fun x => ?_⟩
  apply LinearMap.ext
  intro g
  obtain ⟨U, hxU, v, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.obj g
  change ((stalkFunctor (ModuleCat ℚ) x).map f.hom) (germ F.obj U x hxU v) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact hl U v x hxU

#print axioms exists_sheafMorphism

end

end Mumford.SheafMorphismFromStalks
