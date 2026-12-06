import MumfordUpstream.IntegerResolutionAugmentation
import OAI.Algebra.Homology.MapExtend

/-! The degree-zero augmentation commutes with scalar restriction and
extension from nonnegative to integer cochain indices. -/

namespace MumfordUpstream.ExtendedCoefficientAugmentation

open CategoryTheory HomologicalComplex
open MumfordUpstream.IntegerResolutionAugmentation
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C T : Type*} [Category C] [Category T] [Abelian C] [Abelian T]
    (F : C ⥤ T) [F.Additive]

private abbrev e := ComplexShape.embeddingUpNat
private abbrev W := ComplexShape.up ℕ
private abbrev Z := ComplexShape.up ℤ
private abbrev sz (A : Type*) [Category A] [Abelian A] := HomologicalComplex.single A Z 0
private abbrev sn (A : Type*) [Category A] [Abelian A] := HomologicalComplex.single A W 0

theorem extendCoefficientAugmentation {A : C} {K : CochainComplex C ℕ} (a : (sn C).obj A ⟶ K) :
    (singleMapHomologicalComplex F Z 0).inv.app A ≫
        (F.mapHomologicalComplex Z).map ((extendSingleIso e A 0 0 rfl).inv ≫ extendMap a e) ≫
        (mapExtendCanonicalIso F K e).hom =
      (extendSingleIso e (F.obj A) 0 0 rfl).inv ≫
        extendMap ((singleMapHomologicalComplex F W 0).inv.app A ≫
          (F.mapHomologicalComplex W).map a) e := by
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : j = 0
  · subst j
    let b := (F.mapHomologicalComplex W).obj K
    let z := singleObjXSelf Z 0 A
    let z' := singleObjXSelf Z 0 (F.obj A)
    let n := singleObjXSelf W 0 A
    let n' := singleObjXSelf W 0 (F.obj A)
    let h : e.f 0 = (0 : ℤ) := rfl
    let k := K.extendXIso e h
    let k' := b.extendXIso e h
    let i := (extendSingleIso e A 0 0 rfl).inv
    let i' := (extendSingleIso e (F.obj A) 0 0 rfl).inv
    let s := (singleMapHomologicalComplex F Z 0).inv.app A
    let t := (singleMapHomologicalComplex F W 0).inv.app A
    let b₀ := t ≫ (F.mapHomologicalComplex W).map a
    change s.f 0 ≫ F.map ((i ≫ extendMap a e).f 0) ≫ (mapExtendCanonicalIso F K e).hom.f 0 =
      i'.f 0 ≫ (extendMap b₀ e).f 0
    have hx : (i ≫ extendMap a e).f 0 = z.hom ≫ n.inv ≫ a.f 0 ≫ k.inv := by
      simp only [i,comp_f,extendSingleIso_inv_f,extendMap_f _ _ (show e.f 0 = 0 from rfl),
        Category.assoc,Iso.inv_hom_id_assoc]
      rfl
    have hy : i'.f 0 ≫ (extendMap b₀ e).f 0 =
        z'.hom ≫ n'.inv ≫ b₀.f 0 ≫ k'.inv := by
      simp only [i',extendSingleIso_inv_f,extendMap_f _ _ (show e.f 0 = 0 from rfl),
        Category.assoc]
      let v := ((sn T).obj (F.obj A)).extendXIso e h
      change z'.hom ≫ n'.inv ≫ v.inv ≫ v.hom ≫ b₀.f 0 ≫ k'.inv = _
      rw [v.inv_hom_id_assoc]
    have h₀ : s.f 0 = z'.hom ≫ F.map z.inv := singleMapHomologicalComplex_inv_app_self F Z 0 A
    have h₁ : t.f 0 = n'.hom ≫ F.map n.inv := singleMapHomologicalComplex_inv_app_self F W 0 A
    have h₂ : (mapExtendCanonicalIso F K e).hom.f 0 = F.map k.hom ≫ k'.inv :=
      mapExtendCanonicalIso_hom_f F K e (show e.f 0 = 0 from rfl)
    have hb : b₀.f 0 = t.f 0 ≫ F.map (a.f 0) := rfl
    rw [hx,hy,h₀,h₂,hb,h₁]
    simp only [F.map_comp,Category.assoc,Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc,z.inv_hom_id,F.map_id,Category.id_comp]
    have hk : F.map k.inv ≫ F.map k.hom = 𝟙 _ := (F.mapIso k).inv_hom_id
    rw [reassoc_of% hk]
  · exact (isZero_single_obj_X Z 0 (F.obj A) j hj).eq_of_src _ _

theorem extendCoefficientAugmentation_precomp {A B : C} {K : CochainComplex C ℕ}
    (u : A ⟶ B) (a : (sn C).obj B ⟶ K) :
    (singleMapHomologicalComplex F Z 0).inv.app A ≫
        (F.mapHomologicalComplex Z).map ((sz C).map u ≫ (extendSingleIso e B 0 0 rfl).inv ≫ extendMap a e) ≫
        (mapExtendCanonicalIso F K e).hom =
      (sz T).map (F.map u) ≫ (extendSingleIso e (F.obj B) 0 0 rfl).inv ≫
        extendMap ((singleMapHomologicalComplex F W 0).inv.app B ≫
          (F.mapHomologicalComplex W).map a) e := by
  let v := (singleMapHomologicalComplex F Z 0).inv
  let g := F.mapHomologicalComplex Z
  let b := (extendSingleIso e B 0 0 rfl).inv ≫ extendMap a e
  let r := (mapExtendCanonicalIso F K e).hom
  have hn : (sz T).map (F.map u) ≫ v.app B = v.app A ≫ g.map ((sz C).map u) := v.naturality u
  calc
    _ = v.app A ≫ g.map ((sz C).map u) ≫ g.map b ≫ r := by rw [g.map_comp, Category.assoc]
    _ = (sz T).map (F.map u) ≫ v.app B ≫ g.map b ≫ r :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.map b ≫ r) hn.symm).trans (Category.assoc _ _ _))
    _ = _ := congrArg ((sz T).map (F.map u) ≫ ·) (extendCoefficientAugmentation F a)

#print axioms extendCoefficientAugmentation
#print axioms extendCoefficientAugmentation_precomp

end
end MumfordUpstream.ExtendedCoefficientAugmentation
