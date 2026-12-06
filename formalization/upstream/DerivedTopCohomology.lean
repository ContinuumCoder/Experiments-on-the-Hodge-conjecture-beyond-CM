import Mumford.SingleDegreeNormalization

/-! A map to a complex concentrated in the top degree of its source is
determined by the induced map of cohomology objects. -/

namespace MumfordUpstream.DerivedTopCohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Mumford.CurveDerivedPushforward Mumford.SingleDegreeNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private abbrev t := DerivedCategory.Plus.TStructure.t (C := A)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor A n

private theorem truncGEπ_homology_isIso (n : ℤ) (K : DerivedCategory.Plus A) :
    IsIso ((H n).map (((t (A := A)).truncGEπ n).app K)) := by
  let T := ((t (A := A)).triangleLTGE n).obj K
  have hT := (t (A := A)).triangleLTGE_distinguished n K
  have h₀ : T.obj₁.IsLE (n - 1) := by dsimp [T]; infer_instance
  have h₁ : (T.obj₁⟦(1 : ℤ)⟧).IsLE (n - 2) :=
    (t (A := A)).isLE_shift T.obj₁ (n - 1) 1 (n - 2) (by omega)
  exact homology_second_isIso_of_vanish (H n) T hT
    (DerivedCategory.Plus.isZero_homology_of_isLE _ (n - 1) n (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isLE _ (n - 2) n (by omega))

/-- If the target is concentrated in degree `n` and the source has
no higher cohomology, equality in degree `n` detects equality of maps. -/
theorem hom_ext_top_degree (n : ℤ) {K L : DerivedCategory.Plus A}
    [K.IsLE n] [L.IsLE n] [L.IsGE n] {f g : K ⟶ L}
    (h : (H n).map f = (H n).map g) : f = g := by
  let F := (t (A := A)).truncGE n
  let π := (t (A := A)).truncGEπ n
  let C := H (A := A) n
  let : IsIso (π.app L) := ((t (A := A)).isGE_iff_isIso_truncGEπ_app n L).mp inferInstance
  let : IsIso (C.map (π.app K)) := truncGEπ_homology_isIso n K
  have hn (u : K ⟶ L) : u ≫ π.app L = π.app K ≫ F.map u := π.naturality u
  have hh : C.map (F.map f) = C.map (F.map g) := by
    apply (cancel_epi (C.map (π.app K))).mp
    rw [← C.map_comp, ← hn f, C.map_comp, h, ← C.map_comp, hn g, C.map_comp]
  have hfg : F.map f = F.map g := by
    let : (F.obj K).IsLE n := by dsimp [F]; infer_instance
    let : (F.obj K).IsGE n := by dsimp [F]; infer_instance
    let : (F.obj L).IsLE n := by dsimp [F]; infer_instance
    let : (F.obj L).IsGE n := by dsimp [F]; infer_instance
    apply (cancel_mono (singleDegreeIso (F.obj L) n).hom).mp
    rw [singleDegreeIso_natural n (F.map f), singleDegreeIso_natural n (F.map g), hh]
  apply (cancel_mono (π.app L)).mp
  rw [hn f, hn g, hfg]

private theorem truncLEι_homology_isIso (n : ℤ) (L : DerivedCategory.Plus A) :
    IsIso ((H n).map (((t (A := A)).truncLEι n).app L)) := by
  let T := ((t (A := A)).triangleLEGT n).obj L
  let hT := (t (A := A)).triangleLEGT_distinguished n L
  let M := ((t (A := A)).truncGT n).obj L
  let : M.IsGE (n + 1) := inferInstance
  have hp : IsZero ((H (n - 1)).obj M) :=
    DerivedCategory.Plus.isZero_homology_of_isGE M (n + 1) (n - 1) (by omega)
  have hz : IsZero ((H n).obj M) :=
    DerivedCategory.Plus.isZero_homology_of_isGE M (n + 1) n (by omega)
  have hm : Mono ((H n).map T.mor₁) :=
    ((H 0).homologySequence_exact₁ T hT (n-1) n (by omega)).mono_g (hp.eq_zero_of_src _)
  have he : Epi ((H n).map T.mor₁) :=
    ((H n).map_distinguished_exact T hT).epi_f (hz.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi ((H n).map T.mor₁)

/-- A map from a single cohomology sheaf to a complex with no lower
cohomology is determined by its map in that degree. -/
theorem hom_ext_bottom_degree (n : ℤ) {K L : DerivedCategory.Plus A}
    [K.IsLE n] [K.IsGE n] [L.IsGE n] {f g : K ⟶ L}
    (h : (H n).map f = (H n).map g) : f = g := by
  let F := (t (A := A)).truncLE n
  let ι := (t (A := A)).truncLEι n
  let C := H (A := A) n
  let : IsIso (ι.app K) := ((t (A := A)).isLE_iff_isIso_truncLEι_app n K).mp inferInstance
  let : IsIso (C.map (ι.app L)) := truncLEι_homology_isIso n L
  have hn (u : K ⟶ L) : F.map u ≫ ι.app L = ι.app K ≫ u := ι.naturality u
  have hh : C.map (F.map f) = C.map (F.map g) := by
    apply (cancel_mono (C.map (ι.app L))).mp
    rw [← C.map_comp, hn f, C.map_comp, h, ← C.map_comp, ← hn g, C.map_comp]
  let : (F.obj K).IsLE n := by dsimp [F]; infer_instance
  let : (F.obj L).IsLE n := by dsimp [F]; infer_instance
  let : (F.obj L).IsGE n := by dsimp [F]; infer_instance
  have hfg : F.map f = F.map g := hom_ext_top_degree n hh
  apply (cancel_epi (ι.app K)).mp
  rw [← hn f, ← hn g, hfg]

#print axioms hom_ext_top_degree
#print axioms hom_ext_bottom_degree

end
end MumfordUpstream.DerivedTopCohomology
