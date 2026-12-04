import Mumford.SingleDegreeNormalization

/-! # The natural single layer in the Leray truncation -/

namespace Mumford.LeraySingleLayer

open CategoryTheory Limits Functor Pretriangulated
open Mumford.CurveDerivedPushforward Mumford.SingleDegreeNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private abbrev D := DerivedCategory.Plus A
private abbrev t := DerivedCategory.Plus.TStructure.t (C := A)
private abbrev lower (q : ℤ) := (t (A := A)).truncLT (q + 1)
private abbrev slice (q : ℤ) := lower (A := A) q ⋙ (t (A := A)).truncGE q
private abbrev H (q : ℤ) := DerivedCategory.Plus.homologyFunctor A q

private def lowerToTotal (q : ℤ) : lower (A := A) q ⋙ H q ⟶ H q where
  app K := (H q).map (((t (A := A)).truncLTι (q + 1)).app K)
  naturality K L u := by
    change (H q).map ((lower q).map u) ≫ (H q).map (((t (A := A)).truncLTι (q + 1)).app L) =
      (H q).map (((t (A := A)).truncLTι (q + 1)).app K) ≫ (H q).map u
    rw [← (H q).map_comp, ← (H q).map_comp]
    exact congrArg (H q).map (((t (A := A)).truncLTι (q + 1)).naturality u)

private def lowerToSlice (q : ℤ) : lower (A := A) q ⋙ H q ⟶ slice q ⋙ H q where
  app K := (H q).map (((t (A := A)).truncGEπ q).app ((lower q).obj K))
  naturality K L u := by
    change (H q).map ((lower q).map u) ≫ (H q).map (((t (A := A)).truncGEπ q).app ((lower q).obj L)) =
      (H q).map (((t (A := A)).truncGEπ q).app ((lower q).obj K)) ≫
        (H q).map (((t (A := A)).truncGE q).map ((lower q).map u))
    rw [← (H q).map_comp, ← (H q).map_comp]
    exact congrArg (H q).map (((t (A := A)).truncGEπ q).naturality ((lower q).map u))

private theorem lowerToTotal_isIso (q : ℤ) (K : D (A := A)) : IsIso ((lowerToTotal q).app K) := by
  let h := H (A := A) q
  let T := ((t (A := A)).triangleLTGE (q + 1)).obj K
  have hT := (t (A := A)).triangleLTGE_distinguished (q + 1) K
  have ht₀ : T.obj₃.IsGE (q + 1) := by dsimp [T]; infer_instance
  have ht₁ : T.invRotate.obj₁.IsGE (q + 2) := (t (A := A)).isGE_shift T.obj₃ (q + 1) (-1) (q + 2) (by omega)
  have ht₂ : (T.invRotate.obj₁⟦(1 : ℤ)⟧).IsGE (q + 1) :=
    (t (A := A)).isGE_shift T.invRotate.obj₁ (q + 2) 1 (q + 1) (by omega)
  exact homology_second_isIso_of_vanish h T.invRotate (inv_rot_of_distTriang _ hT)
    (DerivedCategory.Plus.isZero_homology_of_isGE _ (q + 2) q (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isGE _ (q + 1) q (by omega))

private theorem lowerToSlice_isIso (q : ℤ) (K : D (A := A)) : IsIso ((lowerToSlice q).app K) := by
  let h := H (A := A) q
  let T := ((t (A := A)).triangleLTGE q).obj ((lower q).obj K)
  have hT := (t (A := A)).triangleLTGE_distinguished q ((lower q).obj K)
  have ht₀ : T.obj₁.IsLE (q - 1) := by dsimp [T]; infer_instance
  have ht₁ : (T.obj₁⟦(1 : ℤ)⟧).IsLE (q - 2) := (t (A := A)).isLE_shift T.obj₁ (q - 1) 1 (q - 2) (by omega)
  exact homology_second_isIso_of_vanish h T hT
    (DerivedCategory.Plus.isZero_homology_of_isLE _ (q - 1) q (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isLE _ (q - 2) q (by omega))

/-- The only potentially nonzero cohomology of the q-th layer is
naturally the q-th cohomology of the original complex. -/
def sliceCohomologyIso (q : ℤ) : slice (A := A) q ⋙ H q ≅ H q :=
  letI : IsIso (lowerToTotal (A := A) q) := (NatTrans.isIso_iff_isIso_app _).2 (lowerToTotal_isIso q)
  letI : IsIso (lowerToSlice (A := A) q) := (NatTrans.isIso_iff_isIso_app _).2 (lowerToSlice_isIso q)
  (asIso (lowerToSlice q)).symm ≪≫ asIso (lowerToTotal q)

/-- The cohomology of the map to the single layer and its canonical
identification equal the cohomology of the lower truncation inclusion. -/
theorem sliceCohomologyIso_comp (q : ℤ) (K : D (A := A)) :
    (H q).map (((t (A := A)).truncGEπ q).app ((lower q).obj K)) ≫ (sliceCohomologyIso q).hom.app K =
      (H q).map (((t (A := A)).truncLTι (q + 1)).app K) := by
  let : IsIso (lowerToSlice (A := A) q) := (NatTrans.isIso_iff_isIso_app _).2 (lowerToSlice_isIso q)
  let e := asIso (lowerToSlice (A := A) q)
  change e.hom.app K ≫ e.inv.app K ≫ (lowerToTotal q).app K = _
  rw [e.hom_inv_id_app_assoc]
  rfl

private instance slice_isGE (q : ℤ) (K : D (A := A)) : ((slice q).obj K).IsGE q := by
  change (((t (A := A)).truncGE q).obj ((lower q).obj K)).IsGE q
  infer_instance

private instance slice_isLE (q : ℤ) (K : D (A := A)) : ((slice q).obj K).IsLE q := by
  have : ((lower q).obj K).IsLE q := by
    exact (t (A := A)).isLE_truncLT_obj K (q + 1) q (le_refl _)
  change (((t (A := A)).truncGE q).obj ((lower q).obj K)).IsLE q
  infer_instance

/-- The q-th Leray layer, functorially in the coefficient complex, is
its q-th cohomology sheaf placed in degree q. -/
def sliceSingleIso (q : ℤ) : slice (A := A) q ≅ H q ⋙ DerivedCategory.Plus.singleFunctor A q :=
  let S := DerivedCategory.Plus.singleFunctor A q
  let e : slice (A := A) q ≅ (slice q ⋙ H q) ⋙ S :=
    NatIso.ofComponents (fun K => singleDegreeIso ((slice q).obj K) q)
      (fun u => singleDegreeIso_natural q ((slice q).map u))
  e ≪≫ isoWhiskerRight (sliceCohomologyIso q) S

/-- The top layer map of the lower truncation, with its ordinary
coefficient sheaf in degree q. -/
def lowerToSingle (q : ℤ) (K : D (A := A)) :
    (lower q).obj K ⟶ (DerivedCategory.Plus.singleFunctor A q).obj ((H q).obj K) :=
  ((t (A := A)).truncGEπ q).app ((lower q).obj K) ≫ (sliceSingleIso q).hom.app K

theorem lowerToSingle_homology_isIso (q : ℤ) (K : D (A := A)) :
    IsIso ((H q).map (lowerToSingle q K)) := by
  let : IsIso ((lowerToSlice q).app K) := lowerToSlice_isIso q K
  rw [lowerToSingle, Functor.map_comp]
  change IsIso ((lowerToSlice q).app K ≫ (H q).map ((sliceSingleIso q).hom.app K))
  infer_instance

#print axioms sliceSingleIso
#print axioms sliceCohomologyIso_comp

end

end Mumford.LeraySingleLayer
