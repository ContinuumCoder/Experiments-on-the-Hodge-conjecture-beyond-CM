import Mumford.TwoTermHypercohomology
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Double

/-! Termwise short exact sequences for the two terms of a residue complex. -/

namespace MumfordUpstream.TwoTermResidueSequence

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open Mumford.TwoTermHypercohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category C] [Abelian C]

private abbrev sMap {A B : C} (f : A ⟶ B) (n : ℤ) :=
  (CochainComplex.singleFunctor C n).map f

private theorem up_prev (j : ℤ) : ∃ i, (ComplexShape.up ℤ).Rel i j :=
  ⟨j - 1, by change j - 1 + 1 = j; omega⟩

private def arrows {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) :
    Arrow.mk (sMap f n) ⟶ Arrow.mk (sMap g n) :=
  Arrow.homMk (sMap a n) (sMap b n) (by
    change sMap a n ≫ sMap g n = sMap f n ≫ sMap b n
    simpa only [Functor.map_comp] using congrArg (sMap · n) h)

private def mapTwoTerm {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) :
    twoTerm f n ⟶ twoTerm g n :=
  (CochainComplex.Plus.fullyFaithfulι C).preimage
    (mapArrowHom (sMap f n) (sMap g n) up_prev (arrows a b h n))

@[reassoc]
private theorem fst_mapArrowHom {F F' G G' : CochainComplex C ℤ}
    {f : F ⟶ G} {g : F' ⟶ G'} (a : Arrow.mk f ⟶ Arrow.mk g) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    (mapArrowHom f g up_prev a).f i ≫ fstX g i j h = fstX f i j h ≫ a.left.f j := by
  simp [mapArrowHom, desc_f _ _ _ _ _ h, inrCompHomotopy_hom _ _ _ _ h]

@[reassoc]
private theorem snd_mapArrowHom {F F' G G' : CochainComplex C ℤ}
    {f : F ⟶ G} {g : F' ⟶ G'} (a : Arrow.mk f ⟶ Arrow.mk g) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    (mapArrowHom f g up_prev a).f i ≫ sndX g i = sndX f i ≫ a.right.f i := by
  simp [mapArrowHom, desc_f _ _ _ _ _ h, inrCompHomotopy_hom _ _ _ _ h]

private def firstIso {A B : C} (f : A ⟶ B) (n i : ℤ)
    (h : (ComplexShape.up ℤ).Rel i n) (hi : i ≠ n) : (twoTerm f n).obj.X i ≅ A :=
  XIsoBiprod (sMap f n) i n h ≪≫
    (isoBiprodZero (isZero_single_obj_X (.up ℤ) n B i hi)).symm ≪≫
    singleObjXSelf (.up ℤ) n A

private theorem up_next (n : ℤ) : (ComplexShape.up ℤ).next n = n + 1 :=
  (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)

private theorem rel_next (n : ℤ) : (ComplexShape.up ℤ).Rel n ((ComplexShape.up ℤ).next n) := by
  rw [up_next]
  rfl

private def lastIso {A B : C} (f : A ⟶ B) (n : ℤ) : (twoTerm f n).obj.X n ≅ B :=
  XIsoBiprod (sMap f n) n _ (rel_next n) ≪≫
    (isoZeroBiprod (isZero_single_obj_X (.up ℤ) n A _ (by rw [up_next]; omega))).symm ≪≫
    singleObjXSelf (.up ℤ) n B

private theorem firstIso_hom {A B : C} (f : A ⟶ B) (n i : ℤ)
    (h : (ComplexShape.up ℤ).Rel i n) (hi : i ≠ n) :
    (firstIso f n i h hi).hom = fstX (sMap f n) i n h ≫ (singleObjXSelf (.up ℤ) n A).hom := by
  simp only [firstIso, Iso.trans_hom, Iso.symm_hom, isoBiprodZero_inv, fstX, Category.assoc]

private theorem lastIso_hom {A B : C} (f : A ⟶ B) (n : ℤ) :
    (lastIso f n).hom = sndX (sMap f n) n ≫ (singleObjXSelf (.up ℤ) n B).hom := by
  simp only [lastIso, Iso.trans_hom, Iso.symm_hom, isoZeroBiprod_inv, sndX,
    dite_eq_left (rel_next n), Category.assoc]

private theorem firstIso_naturality {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n i : ℤ)
    (hn : (ComplexShape.up ℤ).Rel i n) (hi : i ≠ n) :
    ((CochainComplex.Plus.ι C).map (mapTwoTerm a b h n)).f i ≫ (firstIso g n i hn hi).hom =
      (firstIso f n i hn hi).hom ≫ a := by
  change (mapArrowHom _ _ up_prev (arrows a b h n)).f i ≫ _ = _
  simp only [firstIso_hom, Category.assoc]
  rw [fst_mapArrowHom_assoc]
  have ha : (sMap a n).f n ≫ (singleObjXSelf (.up ℤ) n A').hom =
      (singleObjXSelf (.up ℤ) n A).hom ≫ a := by
    simp [sMap, CochainComplex.singleFunctor, single_map_f_self, Category.assoc]
  exact congrArg (fun m => fstX (sMap f n) i n hn ≫ m) ha

private theorem lastIso_naturality {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) :
    ((CochainComplex.Plus.ι C).map (mapTwoTerm a b h n)).f n ≫ (lastIso g n).hom =
      (lastIso f n).hom ≫ b := by
  change (mapArrowHom _ _ up_prev (arrows a b h n)).f n ≫ _ = _
  have hn : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  simp only [lastIso_hom, Category.assoc]
  rw [snd_mapArrowHom_assoc _ _ _ hn]
  have hb : (sMap b n).f n ≫ (singleObjXSelf (.up ℤ) n B').hom =
      (singleObjXSelf (.up ℤ) n B).hom ≫ b := by
    simp [sMap, CochainComplex.singleFunctor, single_map_f_self, Category.assoc]
  exact congrArg (fun m => sndX (sMap f n) n ≫ m) hb

private theorem obj_isZero {A B : C} (f : A ⟶ B) (n i : ℤ) (h₀ : i + 1 ≠ n) (h₁ : i ≠ n) :
    IsZero ((twoTerm f n).obj.X i) :=
  (CochainComplex.mappingCone.isZero_X_iff (sMap f n) i).mpr
    ⟨isZero_single_obj_X (.up ℤ) n A (i + 1) h₀, isZero_single_obj_X (.up ℤ) n B i h₁⟩

private theorem preceding_rel (n : ℤ) : (ComplexShape.up ℤ).Rel (n-1) n := by
  change n - 1 + 1 = n
  omega

private theorem preceding_ne (n : ℤ) : n - 1 ≠ n := by omega

abbrev twoTermPreviousTermIso {A B : C} (f : A ⟶ B) (n : ℤ) :=
  firstIso f n (n-1) (preceding_rel n) (preceding_ne n)

abbrev twoTermLastTermIso {A B : C} (f : A ⟶ B) (n : ℤ) := lastIso f n

theorem lastTermInclusion_f_comp_lastTermIso {A B : C} (f : A ⟶ B) (n : ℤ) :
    (lastTermInclusion f n).hom.f n ≫ (twoTermLastTermIso f n).hom =
      (singleObjXSelf (.up ℤ) n B).hom := by
  rw [show (twoTermLastTermIso f n).hom = sndX (sMap f n) n ≫ _ from lastIso_hom f n]
  change inrX (sMap f n) n ≫ sndX (sMap f n) n ≫ _ = _
  rw [← Category.assoc, inrX_sndX, Category.id_comp]

theorem twoTermPreviousTermIso_hom {A B : C} (f : A ⟶ B) (n : ℤ)
    (h : (ComplexShape.up ℤ).Rel (n-1) n) :
    (twoTermPreviousTermIso f n).hom =
      (XIsoBiprod (sMap f n) (n-1) n h).hom ≫
        biprod.fst ≫ (singleObjXSelf (.up ℤ) n A).hom := by
  simpa only [twoTermPreviousTermIso, fstX, Category.assoc] using
    firstIso_hom f n (n-1) h (preceding_ne n)

theorem twoTerm_d_comp_last {A B : C} (f : A ⟶ B) (n : ℤ) :
    (twoTerm f n).obj.d (n-1) n ≫ (lastIso f n).hom =
      (firstIso f n (n-1) (preceding_rel n) (preceding_ne n)).hom ≫ f := by
  let h := preceding_rel n
  simp only [lastIso_hom,firstIso_hom,Category.assoc]
  change (d (sMap f n) (n-1) n) ≫ sndX (sMap f n) n ≫ _ = _
  rw [d_sndX_assoc _ _ _ h]
  have hz : ((CochainComplex.singleFunctor C n).obj B).d (n-1) n = 0 :=
    (isZero_single_obj_X (.up ℤ) n B (n-1) (preceding_ne n)).eq_of_src _ _
  rw [hz,comp_zero,add_zero,Category.assoc]
  refine congrArg (fun m => fstX (sMap f n) (n-1) n h ≫ m) ?_
  simp [sMap,CochainComplex.singleFunctor,single_map_f_self,Category.assoc]

/-- The mapping cone used for hypercohomology is the literal
two-term complex with the stated sign on its differential. -/
def twoTermDoubleIso {A B : C} (f : A ⟶ B) (n : ℤ) :
    double f (preceding_rel n) ≅ (twoTerm f n).obj := by
  let e := firstIso f n (n-1) (preceding_rel n) (preceding_ne n)
  let e' := lastIso f n
  have h : e.inv ≫ (twoTerm f n).obj.d (n-1) n = f ≫ e'.inv := by
    rw [← cancel_mono e'.hom,Category.assoc,Category.assoc,twoTerm_d_comp_last]
    simp [← Category.assoc,e,e']
  have hz (k : ℤ) (hk : (ComplexShape.up ℤ).Rel n k) : e'.inv ≫ (twoTerm f n).obj.d n k = 0 := by
    change n + 1 = k at hk
    apply (obj_isZero f n k (by omega) (by omega)).eq_of_tgt
  let m := mkHomFromDouble (preceding_rel n) (preceding_ne n) e.inv e'.inv h hz
  have hM (k : ℤ) : IsIso (m.f k) := by
    by_cases h₀ : k = n-1
    · subst k
      dsimp only [m]
      rw [mkHomFromDouble_f₀]
      infer_instance
    · by_cases h₁ : k = n
      · subst k
        dsimp only [m]
        rw [mkHomFromDouble_f₁]
        infer_instance
      · exact (isZero_double_X f (preceding_rel n) k h₀ h₁).isIso
          (obj_isZero f n k (by omega) h₁) (m.f k)
  let : ∀ k, IsIso (m.f k) := hM
  exact @asIso _ _ _ _ m (Hom.isIso_of_components m)

def twoTermHom {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) :
    twoTerm f n ⟶ twoTerm g n :=
  mapTwoTerm a b h n

theorem twoTermHom_previous {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) :
    (twoTermHom a b h n).hom.f (n-1) ≫ (twoTermPreviousTermIso g n).hom =
      (twoTermPreviousTermIso f n).hom ≫ a :=
  firstIso_naturality a b h n (n-1) (preceding_rel n) (preceding_ne n)

theorem twoTermHom_last {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) :
    (twoTermHom a b h n).hom.f n ≫ (twoTermLastTermIso g n).hom =
      (twoTermLastTermIso f n).hom ≫ b :=
  lastIso_naturality a b h n

theorem twoTermHom_ext {A B : C} (f : A ⟶ B) {n : ℤ} {K : CochainComplex C ℤ}
    {a b : (twoTerm f n).obj ⟶ K}
    (h₀ : a.f (n-1) = b.f (n-1)) (h₁ : a.f n = b.f n) : a = b := by
  apply HomologicalComplex.Hom.ext
  funext k
  by_cases hk : k = n-1
  · subst k
    exact h₀
  · by_cases hk' : k = n
    · subst k
      exact h₁
    · exact (obj_isZero f n k (by omega) hk').eq_of_src _ _

/-- An image of a two-term map is invertible in each degree whenever
both coefficient maps have invertible images. -/
theorem twoTermHom_map_f_isIso {K : Type*} [Category K] [HasZeroMorphisms K]
    (F : C ⥤ K) [F.PreservesZeroMorphisms] {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n k : ℤ)
    (ha : IsIso (F.map a)) (hb : IsIso (F.map b)) :
    IsIso (F.map (((CochainComplex.Plus.ι C).map (twoTermHom a b h n)).f k)) := by
  let m := CochainComplex.Plus.ι C |>.map (twoTermHom a b h n)
  have iso_of_naturality {L R L' R' : C} (x : L ⟶ R) (y : L' ⟶ R')
      (e : L ≅ L') (e' : R ≅ R') (hh : x ≫ e'.hom = e.hom ≫ y) (hy : IsIso (F.map y)) :
      IsIso (F.map x) := by
    have hx : x = e.hom ≫ y ≫ e'.inv := by rw [← Category.assoc,← hh,Category.assoc,e'.hom_inv_id,Category.comp_id]
    rw [hx,Functor.map_comp,Functor.map_comp]
    infer_instance
  by_cases h₀ : k = n-1
  · subst k
    exact iso_of_naturality (m.f (n-1)) a (twoTermPreviousTermIso f n) (twoTermPreviousTermIso g n)
      (firstIso_naturality a b h n (n-1) (preceding_rel n) (preceding_ne n)) ha
  · by_cases h₁ : k = n
    · subst k
      exact iso_of_naturality (m.f n) b (twoTermLastTermIso f n) (twoTermLastTermIso g n)
        (lastIso_naturality a b h n) hb
    · have h₀' : k + 1 ≠ n := by omega
      exact (F.map_isZero (obj_isZero f n k h₀' h₁)).isIso
        (F.map_isZero (obj_isZero g n k h₀' h₁)) (F.map (m.f k))

#print axioms twoTermHom_map_f_isIso

/-- A map of two-term complexes acts on a representative in the last
term by its last component. -/
theorem lastTermInclusion_comp_twoTermHom {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g = f ≫ b) (n : ℤ) :
    lastTermInclusion f n ≫ twoTermHom a b h n =
      ((CochainComplex.Plus.fullyFaithfulι C).preimage
        (X := single B n) (Y := single B' n) (sMap b n)) ≫ lastTermInclusion g n := by
  let I := CochainComplex.Plus.ι C
  apply I.map_injective
  simp only [Functor.map_comp,lastTermInclusion,twoTermHom,mapTwoTerm,Functor.FullyFaithful.map_preimage]
  change homotopyCofiber.inr (sMap f n) ≫ mapArrowHom (sMap f n) (sMap g n) up_prev (arrows a b h n) =
    sMap b n ≫ homotopyCofiber.inr (sMap g n)
  rw [mapArrowHom, homotopyCofiber.inr_desc]
  rfl

variable (A B : ShortComplex C) (d : A ⟶ B)

/-- The morphisms of the termwise exact sequence in the two-term placement. -/
def twoTermSequence (n : ℤ) : ShortComplex (CochainComplex.Plus C) :=
  ShortComplex.mk (mapTwoTerm A.f B.f d.comm₁₂.symm n) (mapTwoTerm A.g B.g d.comm₂₃.symm n) (by
    apply (CochainComplex.Plus.ι C).map_injective
    change mapArrowHom _ _ up_prev (arrows A.f B.f d.comm₁₂.symm n) ≫
      mapArrowHom _ _ up_prev (arrows A.g B.g d.comm₂₃.symm n) = 0
    rw [← mapArrowHom_comp]
    have ha : arrows A.f B.f d.comm₁₂.symm n ≫ arrows A.g B.g d.comm₂₃.symm n = 0 := by
      ext <;> simp [arrows, ← Functor.map_comp, A.zero, B.zero]
    rw [ha]
    ext i
    simp [mapArrowHom, desc_f _ _ _ i (i + 1) (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)])

/-- Exact rows in degrees `n - 1` and `n` give a literal short exact sequence
of the mapping-cone complexes used by `twoTerm`. -/
theorem twoTermSequence_shortExact (hA : A.ShortExact) (hB : B.ShortExact) (n : ℤ) :
    ((twoTermSequence A B d n).map (CochainComplex.Plus.ι C)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  by_cases h₁ : i = n
  · subst i
    refine ShortComplex.shortExact_of_iso ?_ hB
    exact (ShortComplex.isoMk (lastIso d.τ₁ n) (lastIso d.τ₂ n) (lastIso d.τ₃ n)
      (lastIso_naturality A.f B.f d.comm₁₂.symm n).symm
      (lastIso_naturality A.g B.g d.comm₂₃.symm n).symm).symm
  · by_cases h₀ : i + 1 = n
    · have hh : (ComplexShape.up ℤ).Rel i n := h₀
      refine ShortComplex.shortExact_of_iso ?_ hA
      exact (ShortComplex.isoMk (firstIso d.τ₁ n i hh h₁) (firstIso d.τ₂ n i hh h₁)
        (firstIso d.τ₃ n i hh h₁) (firstIso_naturality A.f B.f d.comm₁₂.symm n i hh h₁).symm
        (firstIso_naturality A.g B.g d.comm₂₃.symm n i hh h₁).symm).symm
    · exact ShortComplex.Splitting.shortExact
        { r := 0
          s := 0
          f_r := (obj_isZero d.τ₁ n i h₀ h₁).eq_of_src _ _
          s_g := (obj_isZero d.τ₃ n i h₀ h₁).eq_of_tgt _ _
          id := (obj_isZero d.τ₂ n i h₀ h₁).eq_of_src _ _ }

#print axioms twoTermSequence_shortExact
#print axioms twoTermDoubleIso

end
end MumfordUpstream.TwoTermResidueSequence
