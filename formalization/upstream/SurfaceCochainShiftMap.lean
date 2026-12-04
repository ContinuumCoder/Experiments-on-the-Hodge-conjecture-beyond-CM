import MumfordUpstream.SurfaceCochainShift
import OAI.Algebra.Homology.MapExtend

/-! # Mapping and extension of degree-four cochain operations -/

namespace MumfordUpstream.SurfaceCochainShiftMap

open CategoryTheory Limits HomologicalComplex
open MumfordUpstream.SurfaceCochainShift
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev E := ComplexShape.embeddingUpNat

variable {A B : Type*} [Category A] [Category B] [HasZeroObject A] [HasZeroObject B]
  [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive]

private abbrev FN := F.mapHomologicalComplex (.up ℕ)
private abbrev FZ := F.mapHomologicalComplex (.up ℤ)

variable {K L : CochainComplex A ℕ} (m : ∀ n, K.X n ⟶ L.X (4+n))
  (hm : ∀ n, m n ≫ L.d (4 + n) (4 + (n + 1)) = K.d n (n+1) ≫ m (n+1))

include hm in
private theorem mapped_component_d (n : ℕ) :
    F.map (m n) ≫ ((FN F).obj L).d (4+n) (4+(n+1)) =
      ((FN F).obj K).d n (n+1) ≫ F.map (m (n+1)) := by
  change F.map (m n) ≫ F.map (L.d (4+n) (4+(n+1))) = F.map (K.d n (n+1)) ≫ F.map (m (n+1))
  rw [← F.map_comp, ← F.map_comp, hm]

/-- Applying an additive functor to a shifted operation is the operation
on the images, through the canonical shift and degree identifications. -/
theorem map_shiftedMap :
    (FZ F).map (shiftedMap K L m hm) ≫ (mapExtendCanonicalIso F L E).hom =
      ((FZ F).commShiftIso (-4 : ℤ)).hom.app (K.extend E) ≫
        (shiftFunctor _ (-4 : ℤ)).map (mapExtendCanonicalIso F K E).hom ≫
        shiftedMap ((FN F).obj K) ((FN F).obj L) (fun n => F.map (m n)) (mapped_component_d F m hm) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : 4 ≤ i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ((4+n : ℕ) : ℤ) := ⟨(i-4).toNat, by omega⟩
    let a := ((4+n : ℕ) : ℤ)
    have hK : E.f n = a + (-4 : ℤ) := by change (n : ℤ) = _; dsimp [a]; omega
    have hL : E.f (4+n) = a := rfl
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f, shiftedMap_f]
    change F.map ((K.extendXIso E hK).hom ≫ m n ≫ (L.extendXIso E hL).inv) ≫
      (mapExtendCanonicalIso F L E).hom.f a =
      𝟙 (F.obj ((K.extend E).X (a + (-4 : ℤ)))) ≫
        (mapExtendCanonicalIso F K E).hom.f (a + (-4 : ℤ)) ≫
        (((FN F).obj K).extendXIso E hK).hom ≫ F.map (m n) ≫ (((FN F).obj L).extendXIso E hL).inv
    rw [Category.id_comp]
    rw [mapExtendCanonicalIso_hom_f F K E hK, mapExtendCanonicalIso_hom_f F L E hL]
    simp only [Functor.map_comp, Category.assoc]
    have h := (F.mapIso (L.extendXIso E hL)).inv_hom_id_assoc
      (((FN F).obj L).extendXIso E hL).inv
    change F.map (L.extendXIso E hL).inv ≫ F.map (L.extendXIso E hL).hom ≫ _ = _ at h
    rw [Iso.inv_hom_id_assoc, h]
  · have hz : IsZero (((K.extend E)⟦(-4 : ℤ)⟧).X i) := by
      change IsZero ((K.extend E).X (i + (-4 : ℤ)))
      exact K.isZero_extend_X E _ (by intro n; change (n : ℤ) ≠ _; omega)
    exact (F.map_isZero hz).eq_of_src _ _

#print axioms map_shiftedMap

section Naturality

variable {A₀ : Type*} [Category A₀] [HasZeroObject A₀] [Preadditive A₀]
  {K₀ L₀ K₁ L₁ : CochainComplex A₀ ℕ} (a : K₀ ⟶ K₁) (b : L₀ ⟶ L₁)
  (m₀ : ∀ n, K₀.X n ⟶ L₀.X (4+n)) (m₁ : ∀ n, K₁.X n ⟶ L₁.X (4+n))
  (hm₀ : ∀ n, m₀ n ≫ L₀.d (4+n) (4+(n+1)) = K₀.d n (n+1) ≫ m₀ (n+1))
  (hm₁ : ∀ n, m₁ n ≫ L₁.d (4+n) (4+(n+1)) = K₁.d n (n+1) ≫ m₁ (n+1))

/-- A square written in the original nonnegative cochain degrees gives
the same square after forming the actual shift. -/
theorem shiftedMap_naturality (h : ∀ n, a.f n ≫ m₁ n = m₀ n ≫ b.f (4+n)) :
    (shiftFunctor _ (-4 : ℤ)).map (extendMap a E) ≫ shiftedMap K₁ L₁ m₁ hm₁ =
      shiftedMap K₀ L₀ m₀ hm₀ ≫ extendMap b E := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : 4 ≤ i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ((4+n : ℕ) : ℤ) := ⟨(i-4).toNat, by omega⟩
    let j := ((4+n : ℕ) : ℤ)
    have hK : E.f n = j + (-4 : ℤ) := by change (n : ℤ) = _; dsimp [j]; omega
    have hL : E.f (4+n) = j := rfl
    change (extendMap a E).f (j + (-4 : ℤ)) ≫ (shiftedMap K₁ L₁ m₁ hm₁).f j =
      (shiftedMap K₀ L₀ m₀ hm₀).f j ≫ (extendMap b E).f j
    have h₀ := shiftedMap_f K₀ L₀ m₀ hm₀ n
    have h₁ := shiftedMap_f K₁ L₁ m₁ hm₁ n
    change (shiftedMap K₀ L₀ m₀ hm₀).f j =
      (K₀.extendXIso E hK).hom ≫ m₀ n ≫ (L₀.extendXIso E hL).inv at h₀
    change (shiftedMap K₁ L₁ m₁ hm₁).f j =
      (K₁.extendXIso E hK).hom ≫ m₁ n ≫ (L₁.extendXIso E hL).inv at h₁
    rw [extendMap_f a E hK, extendMap_f b E hL, h₀, h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [Category.assoc] using
      congrArg (fun t => (K₀.extendXIso E hK).hom ≫ t ≫ (L₁.extendXIso E hL).inv) (h n)
  · have hz : IsZero (((K₀.extend E)⟦(-4 : ℤ)⟧).X i) := by
      change IsZero ((K₀.extend E).X (i + (-4 : ℤ)))
      exact K₀.isZero_extend_X E _ (by intro n; change (n : ℤ) ≠ _; omega)
    exact hz.eq_of_src _ _

#print axioms shiftedMap_naturality

end Naturality

end

end MumfordUpstream.SurfaceCochainShiftMap
