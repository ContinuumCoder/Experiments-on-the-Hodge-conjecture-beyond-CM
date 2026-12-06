import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.OpenSheaf
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames

/-! Sheafification of native algebraic exterior forms. -/

namespace MumfordUpstream.CubicProjectiveExteriorSections

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

/-- Regard an exterior form in the coefficient algebra of an open as a
section of the corresponding sheaf of forms. -/
def nativeExteriorSection (X : Over ProjectiveSpace.complexBase) (n : ℕ) (U : X.left.Opens)
    (ω : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n).obj (op U)) :
    Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf X n, U) :=
  ((PresheafOfModules.sheafificationAdjunction.{0} (R := X.left.ringCatSheaf)
      (𝟙 X.left.ringCatSheaf.obj)).unit.app (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n)).app (op U) ω

def nativeExteriorSectionLinearMap (X : Over ProjectiveSpace.complexBase) (n : ℕ) (U : X.left.Opens) :
    (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n).obj (op U) →ₗ[X.left.ringCatSheaf.obj.obj (op U)]
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf X n).val.obj (op U) :=
  (((PresheafOfModules.sheafificationAdjunction.{0} (R := X.left.ringCatSheaf)
    (𝟙 X.left.ringCatSheaf.obj)).unit.app (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n)).app (op U)).hom

theorem nativeExteriorSection_restrict (X : Over ProjectiveSpace.complexBase) (n : ℕ)
    {U V : X.left.Opens} (h : V ≤ U) (ω : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n).obj (op U)) :
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf X n).presheaf.map (homOfLE h).op
        (nativeExteriorSection X n U ω) =
      nativeExteriorSection X n V ((Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n).map (homOfLE h).op ω) :=
  (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction.{0} (R := X.left.ringCatSheaf)
      (𝟙 X.left.ringCatSheaf.obj)).unit.app (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n))
    (homOfLE h).op ω).symm

theorem nativeExteriorSection_smul (X : Over ProjectiveSpace.complexBase) (n : ℕ) (U : X.left.Opens)
    (r : Γ(X.left, U)) (ω : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n).obj (op U)) :
    nativeExteriorSection X n U (show (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n).obj (op U) from
      (show X.left.ringCatSheaf.obj.obj (op U) from r) • ω) =
    r • nativeExteriorSection X n U ω :=
  (((PresheafOfModules.sheafificationAdjunction.{0} (R := X.left.ringCatSheaf)
      (𝟙 X.left.ringCatSheaf.obj)).unit.app (Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n)).app (op U)).hom.map_smul r ω

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The open-immersion comparison sends a raw exterior section to the
section on the open subscheme induced by the open-image algebra map. -/
theorem nativeExteriorSection_openImmersion {X Y : Over ProjectiveSpace.complexBase}
    (f : X ⟶ Y) [IsOpenImmersion f.left] (n : ℕ) (U : X.left.Opens)
    (ω : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf Y n).obj (op (f.left ''ᵁ U))) :
    (Exterior.OpenSheaf.exteriorOpenSheafIso f n).hom.val.app (op U)
        (nativeExteriorSection Y n (f.left ''ᵁ U) ω) =
      nativeExteriorSection X n U (Open.ExteriorPresheaf.exteriorOpenModuleMap f n (op U) ω) := by
  let R := X.left.ringCatSheaf
  let T := Y.left.ringCatSheaf
  let S := PresheafOfModules.sheafification.{0} (R := R) (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{0} (R := R) (𝟙 R.obj)
  let ψ := Open.ExteriorPresheaf.openRestrictionRingHom f
  let P := Exterior.ModuleSheaf.exteriorFormsModulePresheaf Y n
  let Q := (PresheafOfModules.pushforward ψ.hom).obj P
  let c := Module.SheafificationRestriction.sheafificationRestrictionIso ψ P
  let E := Open.ExteriorPresheaf.exteriorOpenPresheafIso f n
  let d := S.mapIso E
  let unitY := (PresheafOfModules.sheafificationAdjunction.{0} (R := T) (𝟙 T.obj)).unit.app P
  have hMap : adj.homEquiv Q _ c.hom = (PresheafOfModules.pushforward ψ.hom).map unitY :=
    (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).apply_symm_apply _
  have h₁ := (adj.homEquiv_unit Q _ c.hom).symm.trans hMap
  have h₁' := congrArg (fun a => a.app (op U) ω) h₁
  change c.hom.val.app (op U) ((adj.unit.app Q).app (op U) ω) =
    nativeExteriorSection Y n (f.left ''ᵁ U) ω at h₁'
  have hInv := congrArg (fun a => c.inv.val.app (op U) a) h₁'.symm
  have hci := ConcreteCategory.congr_hom (congrArg (fun a => a.val.app (op U)) c.hom_inv_id)
    ((adj.unit.app Q).app (op U) ω)
  have h₂ : c.inv.val.app (op U) (nativeExteriorSection Y n (f.left ''ᵁ U) ω) =
      (adj.unit.app Q).app (op U) ω := hInv.trans hci
  have hnat := congrArg (fun a => a.app (op U) ω) (adj.unit.naturality E.hom).symm
  change d.hom.val.app (op U) ((adj.unit.app Q).app (op U) ω) =
    nativeExteriorSection X n U (Open.ExteriorPresheaf.exteriorOpenModuleMap f n (op U) ω) at hnat
  change d.hom.val.app (op U) (c.inv.val.app (op U) (nativeExteriorSection Y n (f.left ''ᵁ U) ω)) = _
  exact (congrArg (fun x => d.hom.val.app (op U) x) h₂).trans hnat

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The (s)th generator of the native affine exterior frame is the
sheafification of the exterior product indexed by (s). This identity
holds after restriction to any open of the affine scheme. -/
theorem affineExteriorFreeIso_generator
    (X : Over ProjectiveSpace.complexBase) [IsAffine X.left]
    {I : Type} [LinearOrder I]
    (b : Module.Basis I (Affine.ExteriorRestrictions.globalCoordinateAlgebra X)
      Ω[Affine.ExteriorRestrictions.globalCoordinateAlgebra X⁄ℂ])
    (n : ℕ) (s : Set.powersetCard I n) (U : X.left.Opens) :
    let P := Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n
    let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X n
    let η := (PresheafOfModules.sheafificationAdjunction.{0} (R := X.left.ringCatSheaf)
      (𝟙 X.left.ringCatSheaf.obj)).unit.app P
    (M.freeHomEquiv (Affine.ExteriorQuasicoherent.affineExteriorFreeIso X b n).hom s).val (op U) =
      η.app (op U) (P.map (homOfLE (show U ≤ ⊤ from le_top)).op
        (Affine.ExteriorBases.globalExteriorGenerators X b n s)) := by
  dsimp only
  let J := Opens.grothendieckTopology X.left
  let R := X.left.ringCatSheaf
  let S := Set.powersetCard I n
  let P := Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n
  let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X n
  let b' := Affine.ExteriorBases.globalExteriorGenerators X b n
  let f := Module.FrameBases.Frames.frame R P b'
  let F := PresheafOfModules.sheafification.{0} (R := R) (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{0} (R := R) (𝟙 R.obj)
  let q := F.map f
  have hf : (Affine.ExteriorQuasicoherent.affineExteriorFreeIso X b n).hom =
      FreeSheafHom.homEquiv J R S M q := by
    change (FreeSheafHom.sheafifiedFreeIso J R S).inv ≫ q = _
    change FreeSheafHom.homEquiv J R S _ (𝟙 _) ≫ q = _
    rw [← FreeSheafHom.homEquiv_naturality, Category.id_comp]
    rfl
  rw [hf]
  change (M.freeHomEquiv (M.freeHomEquiv.symm
    (FreeSheafHom.sectionsHomEquiv J R S M q)) s).val (op U) = _
  rw [Equiv.apply_symm_apply]
  change (((adj.homEquiv _ _) q).app (op U)) (ModuleCat.freeMk s) = _
  have ha : (adj.homEquiv _ _) q = f ≫ adj.unit.app P := by
    calc
      _ = (adj.homEquiv _ _) (q ≫ 𝟙 (F.obj P)) :=
        congrArg (adj.homEquiv _ _) (Category.comp_id q).symm
      _ = f ≫ (adj.homEquiv _ _) (𝟙 (F.obj P)) := adj.homEquiv_naturality_left f _
      _ = f ≫ adj.unit.app P := congrArg (f ≫ ·) (adj.homEquiv_id P)
  rw [ha, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  rw [Module.FrameBases.Frames.frame_apply R P b' (op U) s]
  rfl

#print axioms affineExteriorFreeIso_generator
#print axioms nativeExteriorSection_restrict
#print axioms nativeExteriorSection_smul
#print axioms nativeExteriorSection_openImmersion

end

end MumfordUpstream.CubicProjectiveExteriorSections
