import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

/-! An ambient homeomorphism matching the two marked images induces
the compatible homeomorphism on the original marked spaces. -/

namespace MumfordUpstream

open CategoryTheory Set Topology

noncomputable section

variable {A B X Y : TopCat.{0}} (u : A ⟶ X) (v : B ⟶ Y)
  (hu : IsEmbedding u) (hv : IsEmbedding v) (e : Y ≅ X)
  (h : ∀ y : Y, e.hom y ∈ range u ↔ y ∈ range v)

include h in
private theorem markedOpenHomeomorph_range : range (v ≫ e.hom) = range u := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (h (v y)).mpr ⟨y,rfl⟩
  · intro hx
    have he : e.hom (e.inv x) = x := ConcreteCategory.congr_hom e.inv_hom_id x
    obtain ⟨z,hz⟩ := (h (e.inv x)).mp (he.symm ▸ hx)
    exact ⟨z,(congrArg e.hom hz).trans he⟩

/-- The induced homeomorphism of the marked spaces has the actual
ambient map as its composite into the target. -/
def markedOpenHomeomorph : B ≅ A :=
  TopCat.isoOfHomeo (((TopCat.homeoOfIso e).isEmbedding.comp hv).toHomeomorph.trans
    ((Homeomorph.setCongr (markedOpenHomeomorph_range u v e h)).trans hu.toHomeomorph.symm))

theorem markedOpenHomeomorph_comp : (markedOpenHomeomorph u v hu hv e h).hom ≫ u = v ≫ e.hom := by
  ext y
  let E := ((TopCat.homeoOfIso e).isEmbedding.comp hv).toHomeomorph
  let a := (Homeomorph.setCongr (markedOpenHomeomorph_range u v e h)) (E y)
  change u (hu.toHomeomorph.symm a) = (v ≫ e.hom) y
  exact congrArg Subtype.val (hu.toHomeomorph.apply_symm_apply a)

#print axioms markedOpenHomeomorph_comp

end
end MumfordUpstream
