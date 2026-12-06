import MumfordUpstream.DerivedExactCoefficientGlobalSquare

/-! Comparison of global sections and exact coefficient change for a
pushforward between different spaces. -/

namespace MumfordUpstream.DerivedPushforwardCoefficient

open CategoryTheory CategoryTheory.Limits
open Mumford.DeligneIntersectionComplex MumfordUpstream.DerivedExactCoefficientGlobalSquare

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {C D E F V W : Type*}
  [Category C] [Category D] [Category E] [Category F] [Category V] [Category W]
  [Abelian C] [Abelian D] [Abelian E] [Abelian F] [Abelian V] [Abelian W]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory F]
  [HasDerivedCategory V] [HasDerivedCategory W]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E] [EnoughInjectives F]
  [EnoughInjectives V] [EnoughInjectives W]

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] :=
  DerivedCategory.Plus.Q (C := A)
private abbrev c {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] := F.mapCochainComplexPlus
private abbrev r {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :=
  F.rightDerivedFunctorPlus
private abbrev u {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :=
  F.rightDerivedFunctorPlusUnit

variable {A B T : Type*} [Category A] [Category B] [Category T] [Abelian A] [Abelian B] [Abelian T]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory T] [EnoughInjectives A]
  [EnoughInjectives B]

/-- The global comparison of a composite pushforward and global sections. -/
def derivedPushSectionsIso (P : A ⥤ B) (J : B ⥤ T) (I : A ⥤ T)
    [P.Additive] [J.Additive] [I.Additive] [P.PreservesInjectiveObjects]
    (a : P ⋙ J ≅ I) : r P ⋙ r J ≅ r I :=
  (rightDerivedCompositionIsoOfPreservesInjectives P J).symm ≪≫ rightDerivedNatIso a

theorem derivedPushSectionsIso_unit (P : A ⥤ B) (J : B ⥤ T) (I : A ⥤ T)
    [P.Additive] [J.Additive] [I.Additive] [P.PreservesInjectiveObjects]
    (a : P ⋙ J ≅ I) (M : CochainComplex.Plus A) :
    (u J).app ((c P).obj M) ≫ (r J).map ((u P).app M) ≫
        (derivedPushSectionsIso P J I a).hom.app ((Q A).obj M) =
      (Q T).map ((mapCochainComplexPlusCompNatIso P J a).hom.app M) ≫ (u I).app M :=
  rightDerivedCompNatIso_normalized P J a (fun M₀ => by
    have (i : ℤ) : Injective (((c P).obj ((InjectiveObject.ι A).mapCochainComplexPlus.obj M₀)).obj.X i) := by
      change Injective (P.obj (M₀.obj.X i).obj)
      infer_instance
    exact isIso_rightDerivedUnit_of_injective J _) M

variable (P : C ⥤ D) (S : E ⥤ F) (U : C ⥤ E) (U' : D ⥤ F)
  [P.Additive] [S.Additive] [U.Additive] [U'.Additive]
  [P.PreservesInjectiveObjects] [U.PreservesInjectiveObjects]
  (φ : P ⋙ U' ≅ U ⋙ S)

/-- Deriving the pushforward and changing coefficients can be performed
in either order, with the specified termwise comparison. -/
def derivedPushCoefficientIso : r P ⋙ r U' ≅ r U ⋙ r S :=
  (rightDerivedCompositionIsoOfPreservesInjectives P U').symm ≪≫
    rightDerivedNatIso φ ≪≫ rightDerivedCompositionIsoOfPreservesInjectives U S

theorem derivedPushCoefficientIso_unit (M : CochainComplex.Plus C) :
    (u U').app ((c P).obj M) ≫ (r U').map ((u P).app M) ≫
        (derivedPushCoefficientIso P S U U' φ).hom.app ((Q C).obj M) =
      (Q F).map ((mapCochainComplexPlusCompNatIso P U' φ).hom.app M) ≫
        (u S).app ((c U).obj M) ≫ (r S).map ((u U).app M) := by
  let X := (Q C).obj M
  let a := (derivedPushSectionsIso P U' (U ⋙ S) φ).hom.app X
  let b := (rightDerivedCompositionIsoOfPreservesInjectives U S).hom.app X
  have h : (derivedPushCoefficientIso P S U U' φ).hom.app X = a ≫ b := by
    simp only [derivedPushCoefficientIso,derivedPushSectionsIso,a,b,Iso.trans_hom,NatTrans.comp_app,
      Category.assoc]
  change (u U').app _ ≫ (r U').map ((u P).app M) ≫ (derivedPushCoefficientIso P S U U' φ).hom.app X = _
  rw [h]
  rw [← Category.assoc ((r U').map ((u P).app M)) a b, ← Category.assoc _ _ b]
  rw [show (u U').app ((c P).obj M) ≫ (r U').map ((u P).app M) ≫ a =
      (Q F).map ((mapCochainComplexPlusCompNatIso P U' φ).hom.app M) ≫ (u (U ⋙ S)).app M
    from derivedPushSectionsIso_unit P U' (U ⋙ S) φ M, Category.assoc]
  exact congrArg (_ ≫ ·) (rightDerivedCompositionOfPreservesInjectives_unit_app U S M)

variable (J : C ⥤ V) (J' : D ⥤ V) (L : E ⥤ W) (L' : F ⥤ W) (K : V ⥤ W)
  [J.Additive] [J'.Additive] [L.Additive] [L'.Additive] [K.Additive] [S.PreservesInjectiveObjects]
  [U'.PreservesInjectiveObjects] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits U'] [PreservesFiniteColimits U']
  (a : P ⋙ J' ≅ J) (b : S ⋙ L' ≅ L)
  (e : J ⋙ K ≅ U ⋙ L) (e' : J' ⋙ K ≅ U' ⋙ L')

private theorem pushforwardGammaSquare_atInjective
    (h : ∀ x : C, K.map (a.hom.app x) ≫ e.hom.app x =
      e'.hom.app (P.obj x) ≫ L'.map (φ.hom.app x) ≫ b.hom.app (U.obj x))
    (M : CochainComplex.Plus C) [∀ i, Injective (M.obj.X i)] :
    (r K).map ((derivedPushSectionsIso P J' J a).hom.app ((Q C).obj M)) ≫
        (derivedExactCoefficientGammaIso U J L K e).hom.app ((Q C).obj M) =
      (derivedExactCoefficientGammaIso U' J' L' K e').hom.app ((r P).obj ((Q C).obj M)) ≫
        (r L').map ((derivedPushCoefficientIso P S U U' φ).hom.app ((Q C).obj M)) ≫
        (derivedPushSectionsIso S L' L b).hom.app ((r U).obj ((Q C).obj M)) := by
  let A := (Q C).obj M
  let X := (c P).obj M
  let Y := (c U).obj M
  let Z := (c S).obj Y
  let Z' := (c U').obj X
  let p := (u P).app M
  let g := (u U).app M
  let a₀ := (mapCochainComplexPlusCompNatIso P J' a).hom.app M
  let b₀ := (mapCochainComplexPlusCompNatIso S L' b).hom.app Y
  let φ₀ := (mapCochainComplexPlusCompNatIso P U' φ).hom.app M
  let e₀ := (mapCochainComplexPlusCompNatIso J K e).hom.app M
  let e₁ := (mapCochainComplexPlusCompNatIso J' K e').hom.app X
  let A₁ := (derivedPushSectionsIso P J' J a).hom
  let B₁ := (derivedPushSectionsIso S L' L b).hom
  let T₁ := (derivedPushCoefficientIso P S U U' φ).hom
  let E₀ := (derivedExactCoefficientGammaIso U J L K e).hom
  let E₁ := (derivedExactCoefficientGammaIso U' J' L' K e').hom
  let w := (u K).app ((c J').obj X) ≫ (r K).map ((u J').app X ≫ (r J').map p)
  have (i : ℤ) : Injective (X.obj.X i) := by change Injective (P.obj (M.obj.X i)); infer_instance
  let : IsIso ((u K).app ((c J').obj X)) := isIso_rightDerivedUnit_of_exact K _
  let : IsIso ((u J').app X) := isIso_rightDerivedUnit_of_injective J' _
  let : IsIso p := isIso_rightDerivedUnit_of_injective P _
  let : Epi w := by dsimp only [w]; infer_instance
  have hc : (c K).map a₀ ≫ e₀ = e₁ ≫ (c L').map φ₀ ≫ b₀ := by
    apply (CochainComplex.Plus.ι W).map_injective
    apply HomologicalComplex.Hom.ext
    funext i
    change K.map (a₀.hom.f i) ≫ e₀.hom.f i = e₁.hom.f i ≫ L'.map (φ₀.hom.f i) ≫ b₀.hom.f i
    simp only [a₀,e₀,e₁,φ₀,b₀,mapCochainComplexPlusCompNatIso_hom_f]
    exact h (M.obj.X i)
  have hA : (u J').app X ≫ (r J').map p ≫ A₁.app A = (Q V).map a₀ ≫ (u J).app M :=
    derivedPushSectionsIso_unit P J' J a M
  have hB : (u L').app Z ≫ (r L').map ((u S).app Y) ≫ B₁.app ((Q E).obj Y) =
      (Q W).map b₀ ≫ (u L).app Y := derivedPushSectionsIso_unit S L' L b Y
  have hT : (u U').app X ≫ (r U').map p ≫ T₁.app A =
      (Q F).map φ₀ ≫ (u S).app Y ≫ (r S).map g := derivedPushCoefficientIso_unit P S U U' φ M
  have hE₀ : (u K).app ((c J).obj M) ≫ (r K).map ((u J).app M) ≫ E₀.app A =
      (Q W).map e₀ ≫ (u L).app Y ≫ (r L).map g := derivedExactCoefficientGammaIso_unit U J L K e M
  have hE₁ : (u K).app ((c J').obj X) ≫ (r K).map ((u J').app X) ≫ E₁.app ((Q D).obj X) =
      (Q W).map e₁ ≫ (u L').app Z' ≫ (r L').map ((u U').app X) :=
    derivedExactCoefficientGammaIso_unit U' J' L' K e' X
  have nk := ((u K).naturality a₀).symm
  have nl := ((u L').naturality φ₀).symm
  have ne := E₁.naturality p
  have nb : (r L').map ((r S).map g) ≫ B₁.app ((r U).obj A) =
      B₁.app ((Q E).obj Y) ≫ (r L).map g := B₁.naturality g
  have hLeft : w ≫ (r K).map (A₁.app A) ≫ E₀.app A =
      (Q W).map ((c K).map a₀ ≫ e₀) ≫ (u L).app Y ≫ (r L).map g := by
    change ((u K).app ((c J').obj X) ≫ (r K).map ((u J').app X ≫ (r J').map p)) ≫ _ = _
    calc
      _ = (u K).app ((c J').obj X) ≫ (r K).map ((u J').app X ≫ (r J').map p ≫ A₁.app A) ≫ E₀.app A := by
        simp only [Functor.map_comp,Category.assoc]
      _ = (Q W).map ((c K).map a₀) ≫
          ((u K).app ((c J).obj M) ≫ (r K).map ((u J).app M) ≫ E₀.app A) := by
        rw [hA,Functor.map_comp]
        simp only [Category.assoc]
        rw [reassoc_of% nk]
      _ = _ := by rw [hE₀,Functor.map_comp]; simp only [Category.assoc]
  have hRight : w ≫ E₁.app ((r P).obj A) ≫ (r L').map (T₁.app A) ≫ B₁.app ((r U).obj A) =
      (Q W).map (e₁ ≫ (c L').map φ₀ ≫ b₀) ≫ (u L).app Y ≫ (r L).map g := by
    change ((u K).app ((c J').obj X) ≫ (r K).map ((u J').app X ≫ (r J').map p)) ≫ _ = _
    calc
      _ = ((u K).app ((c J').obj X) ≫ (r K).map ((u J').app X) ≫ E₁.app ((Q D).obj X)) ≫
          (r L').map ((r U').map p ≫ T₁.app A) ≫ B₁.app ((r U).obj A) := by
        simp only [Functor.map_comp,Category.assoc]
        rw [reassoc_of% ne]
      _ = (Q W).map e₁ ≫ (u L').app Z' ≫ (r L').map ((u U').app X ≫ (r U').map p ≫ T₁.app A) ≫ B₁.app ((r U).obj A) := by
        rw [hE₁]
        simp only [Functor.map_comp,Category.assoc]
      _ = (Q W).map e₁ ≫ (Q W).map ((c L').map φ₀) ≫
          ((u L').app Z ≫ (r L').map ((u S).app Y) ≫ B₁.app ((Q E).obj Y)) ≫ (r L).map g := by
        rw [hT]
        simp only [(r L').map_comp,Category.assoc]
        rw [reassoc_of% nl,nb]
        rfl
      _ = _ := by rw [hB]; simp only [Functor.map_comp,Category.assoc]
  apply (cancel_epi w).mp
  rw [hLeft,hRight,hc]

/-- The forgetful comparison is compatible with actual pushforward
and global sections after passage to hypercohomology. -/
theorem derivedPushforwardGammaSquare
    (h : ∀ x : C, K.map (a.hom.app x) ≫ e.hom.app x =
      e'.hom.app (P.obj x) ≫ L'.map (φ.hom.app x) ≫ b.hom.app (U.obj x))
    (X : DerivedCategory.Plus C) :
    (r K).map ((derivedPushSectionsIso P J' J a).hom.app X) ≫
        (derivedExactCoefficientGammaIso U J L K e).hom.app X =
      (derivedExactCoefficientGammaIso U' J' L' K e').hom.app ((r P).obj X) ≫
        (r L').map ((derivedPushCoefficientIso P S U U' φ).hom.app X) ≫
        (derivedPushSectionsIso S L' L b).hom.app ((r U).obj X) := by
  let I := (InjectiveObject.ι C).mapCochainComplexPlus
  have : (I ⋙ Q C).EssSurj := (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions (Q C)
  let M := (I ⋙ Q C).objPreimage X
  let i := (I ⋙ Q C).objObjPreimageIso X
  let Src := (r P ⋙ r J') ⋙ r K
  let Tgt := r U ⋙ r L
  let α : Src ⟶ Tgt := Functor.whiskerRight (derivedPushSectionsIso P J' J a).hom _ ≫
    (derivedExactCoefficientGammaIso U J L K e).hom
  let β : Src ⟶ Tgt := (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (derivedExactCoefficientGammaIso U' J' L' K e').hom ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedPushCoefficientIso P S U U' φ).hom _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (derivedPushSectionsIso S L' L b).hom
  have hβ (Y : DerivedCategory.Plus C) : β.app Y =
      (derivedExactCoefficientGammaIso U' J' L' K e').hom.app ((r P).obj Y) ≫
        (r L').map ((derivedPushCoefficientIso P S U U' φ).hom.app Y) ≫
        (derivedPushSectionsIso S L' L b).hom.app ((r U).obj Y) := by
    simp only [β,NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,
      Functor.associator_hom_app,Functor.associator_inv_app,Category.id_comp]
    exact Category.id_comp _
  have hM : α.app ((I ⋙ Q C).obj M) = β.app ((I ⋙ Q C).obj M) := by
    have (n : ℤ) : Injective ((I.obj M).obj.X n) := (M.obj.X n).property
    rw [hβ]
    exact pushforwardGammaSquare_atInjective P S U U' φ J J' L L' K a b e e' h (I.obj M)
  have hX : α.app X = β.app X := (cancel_epi (Src.mapIso i).hom).mp
    ((α.naturality i.hom).trans ((congrArg (· ≫ Tgt.map i.hom) hM).trans (β.naturality i.hom).symm))
  exact hX.trans (hβ X)

#print axioms derivedPushSectionsIso_unit
#print axioms derivedPushCoefficientIso_unit
#print axioms derivedPushforwardGammaSquare

end
end MumfordUpstream.DerivedPushforwardCoefficient
