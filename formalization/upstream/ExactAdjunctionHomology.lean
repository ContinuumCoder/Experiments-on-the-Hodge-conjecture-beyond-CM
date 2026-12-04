import MumfordUpstream.ExactHomologyComposition
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Homology comparisons preserve the triangle of an exact adjunction. -/

namespace MumfordUpstream.ExactHomologyComposition

open CategoryTheory CategoryTheory.Limits

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]

variable (F : D ⥤ C) (G : C ⥤ D) (T : C ⥤ E)
  [F.Additive] [G.Additive] [T.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteLimits T] [PreservesFiniteLimits (F ⋙ T)]
  [PreservesFiniteColimits G] [PreservesFiniteColimits T] [PreservesFiniteColimits (F ⋙ T)]

theorem homology_right_triangle (adj : G ⊣ F) (A : ShortComplex D) :
    let B := A.map F
    let Φ := F ⋙ T
    T.map (adj.unit.app B.homology) ≫
      Φ.map ((B.mapHomologyIso G).inv ≫ ShortComplex.homologyMap (A.mapNatTrans adj.counit)) =
      (B.mapHomologyIso T).inv ≫ (A.mapHomologyIso Φ).hom := by
  let B := A.map F
  let C := B.map G
  let Φ := F ⋙ T
  let η : T ⟶ G ⋙ Φ := Functor.whiskerRight adj.unit T
  let ε : C ⟶ A := A.mapNatTrans adj.counit
  let e₁ := B.mapHomologyIso T
  let e₂ := C.mapHomologyIso Φ
  let e₃ := A.mapHomologyIso Φ
  let e₄ := B.mapHomologyIso G
  let v := B.mapNatTrans η
  let w := Φ.mapShortComplex.map ε
  have hw : v ≫ w = 𝟙 _ := by
    ext
    all_goals
      change T.map (adj.unit.app (F.obj _)) ≫ T.map (F.map (adj.counit.app _)) = 𝟙 _
      rw [← T.map_comp, adj.right_triangle_components]
      exact T.map_id _
  have he : (B.mapHomologyIso (G ⋙ Φ)).inv = Φ.map e₄.inv ≫ e₂.inv := by
    apply (cancel_epi (B.mapHomologyIso (G ⋙ Φ)).hom).mp
    rw [Iso.hom_inv_id, mapHomologyIso_comp]
    change 𝟙 _ = (e₂.hom ≫ Φ.map e₄.hom) ≫ Φ.map e₄.inv ≫ e₂.inv
    simp only [Category.assoc, ← Φ.map_comp_assoc, Iso.hom_inv_id, Φ.map_id, Category.id_comp]
  have hv : e₁.inv ≫ ShortComplex.homologyMap v ≫ e₂.hom =
      T.map (adj.unit.app B.homology) ≫ Φ.map e₄.inv := by
    dsimp only [v]
    rw [ShortComplex.homologyMap_mapNatTrans, he]
    change e₁.inv ≫ (e₁.hom ≫ T.map (adj.unit.app B.homology) ≫
      Φ.map e₄.inv ≫ e₂.inv) ≫ e₂.hom = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hn : ShortComplex.homologyMap w ≫ e₃.hom =
      e₂.hom ≫ Φ.map (ShortComplex.homologyMap ε) :=
    ShortComplex.mapHomologyIso_hom_naturality ε Φ
  have hz : ShortComplex.homologyMap v ≫ ShortComplex.homologyMap w = 𝟙 _ := by
    rw [← ShortComplex.homologyMap_comp, hw, ShortComplex.homologyMap_id]
  change T.map (adj.unit.app B.homology) ≫ Φ.map (e₄.inv ≫ ShortComplex.homologyMap ε) =
    e₁.inv ≫ e₃.hom
  rw [Φ.map_comp, ← Category.assoc, ← hv]
  simp only [Category.assoc]
  rw [← hn, ← Category.assoc (ShortComplex.homologyMap v), hz, Category.id_comp]

#print axioms homology_right_triangle

end
end MumfordUpstream.ExactHomologyComposition
