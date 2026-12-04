import OAI.Algebra.Homology.MapExtend

/-! # The canonical cochain extension comparison respects composition of functors -/

namespace MumfordUpstream.CochainExtensionComposition

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {C D E : Type*} [Category C] [Category D] [Category E]
    [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (K : CochainComplex C ℕ)

private abbrev e := ComplexShape.embeddingUpNat

/-- Extending mapped cochains from natural to integer degrees is compatible
with mapping by two successive additive functors. -/
theorem mapExtendCanonicalIso_comp :
    (mapExtendCanonicalIso (F ⋙ G) K e).hom =
      (G.mapHomologicalComplex (.up ℤ)).map (mapExtendCanonicalIso F K e).hom ≫
        (mapExtendCanonicalIso G ((F.mapHomologicalComplex (.up ℕ)).obj K) e).hom := by
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases h : 0 ≤ j
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    let u := K.extendXIso e (i := n) rfl
    let v := ((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso e (i := n) rfl
    let w := (((F ⋙ G).mapHomologicalComplex (.up ℕ)).obj K).extendXIso e (i := n) rfl
    let a := (mapExtendCanonicalIso (F ⋙ G) K e).hom
    let aF := (mapExtendCanonicalIso F K e).hom
    let aG := (mapExtendCanonicalIso G ((F.mapHomologicalComplex (.up ℕ)).obj K) e).hom
    have h₁ : a.f (n : ℤ) = G.map (F.map u.hom) ≫ w.inv :=
      mapExtendCanonicalIso_hom_f (F ⋙ G) K e (i := n) rfl
    have h₂ : aF.f (n : ℤ) = F.map u.hom ≫ v.inv := mapExtendCanonicalIso_hom_f F K e (i := n) rfl
    have h₃ : aG.f (n : ℤ) = G.map v.hom ≫ w.inv :=
      mapExtendCanonicalIso_hom_f G ((F.mapHomologicalComplex (.up ℕ)).obj K) e (i := n) rfl
    change a.f (n : ℤ) = G.map (aF.f (n : ℤ)) ≫ aG.f (n : ℤ)
    rw [h₁, h₂, h₃, G.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
  · have hz : IsZero ((K.extend e).X j) := K.isZero_extend_X e j (fun n hn => by
      change (n : ℤ) = j at hn
      exact h (hn ▸ Int.ofNat_nonneg n))
    exact ((F ⋙ G).map_isZero hz).eq_of_src _ _

#print axioms mapExtendCanonicalIso_comp

end

end MumfordUpstream.CochainExtensionComposition
