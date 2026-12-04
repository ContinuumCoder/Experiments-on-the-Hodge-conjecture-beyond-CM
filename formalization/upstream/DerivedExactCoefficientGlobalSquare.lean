import MumfordUpstream.DerivedExactCohomologyRectangle

/-! # Deriving the global-sections comparison through an exact change of coefficients -/

namespace MumfordUpstream.DerivedExactCoefficientGlobalSquare

open CategoryTheory CategoryTheory.Limits
open Mumford.DeligneIntersectionComplex MumfordUpstream.DerivedExactCohomologyRectangle

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000

variable {C D E V : Type*} [Category C] [Category D] [Category E] [Category V]
  [Abelian C] [Abelian D] [Abelian E] [Abelian V]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory V]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E] [EnoughInjectives V]

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] := DerivedCategory.Plus.Q (C := A)
private abbrev Cc {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] := F.mapCochainComplexPlus
private abbrev d {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :=
  F.rightDerivedFunctorPlus
private abbrev u {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :=
  F.rightDerivedFunctorPlusUnit

variable (P : C ⥤ C) (S : D ⥤ D) (F : C ⥤ D) (J : C ⥤ E) (L : D ⥤ V) (K : E ⥤ V)
  [P.Additive] [S.Additive] [F.Additive] [J.Additive] [L.Additive] [K.Additive]
  [P.PreservesInjectiveObjects] [S.PreservesInjectiveObjects] [F.PreservesInjectiveObjects]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  (α : P ⋙ J ≅ J) (β : S ⋙ L ≅ L) (φ : P ⋙ F ≅ F ⋙ S) (ψ : J ⋙ K ≅ F ⋙ L)

/-- The derived sections comparison for an injective-preserving change in the source. -/
def derivedSectionsRelabelIso {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (G : A ⥤ A) (H : A ⥤ B) [G.Additive] [H.Additive] [G.PreservesInjectiveObjects]
    (s : G ⋙ H ≅ H) : d G ⋙ d H ≅ d H :=
  (rightDerivedCompositionIsoOfPreservesInjectives G H).symm ≪≫ rightDerivedNatIso s

/-- The normalized derived natural comparison of the identity is the identity. -/
theorem rightDerivedNatIso_refl_hom {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    [EnoughInjectives A] [EnoughInjectives B] (F : A ⥤ B) [F.Additive] :
    (rightDerivedNatIso (Iso.refl F)).hom = 𝟙 _ := by
  apply Functor.rightDerived_ext _ F.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso A)
  apply NatTrans.ext
  funext M
  change F.rightDerivedFunctorPlusUnit.app M ≫
      (rightDerivedNatIso (Iso.refl F)).hom.app ((Q A).obj M) =
    F.rightDerivedFunctorPlusUnit.app M ≫ 𝟙 _
  rw [rightDerivedNatIso_refl_unit_app, Category.comp_id]

private theorem derivedSectionsRelabelIso_unit {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (G : A ⥤ A) (H : A ⥤ B) [G.Additive] [H.Additive] [G.PreservesInjectiveObjects]
    (s : G ⋙ H ≅ H) (M : CochainComplex.Plus A) :
    (u H).app ((Cc G).obj M) ≫ (d H).map ((u G).app M) ≫ (derivedSectionsRelabelIso G H s).hom.app ((Q A).obj M) =
      (Q B).map ((mapCochainComplexPlusCompNatIso G H s).hom.app M) ≫ (u H).app M :=
  rightDerivedCompNatIso_normalized G H s (fun B₀ => by
    have (n : ℤ) : Injective (((Cc G).obj ((InjectiveObject.ι A).mapCochainComplexPlus.obj B₀)).obj.X n) := by
      change Injective (G.obj (B₀.obj.X n).obj)
      infer_instance
    exact isIso_rightDerivedUnit_of_injective H _) M

/-- The global comparison between deriving before and after changing coefficients. -/
def derivedExactCoefficientGammaIso : d J ⋙ d K ≅ d F ⋙ d L :=
  (rightDerivedCompositionIsoOfExact J K).symm ≪≫ rightDerivedNatIso ψ ≪≫ rightDerivedCompositionIsoOfPreservesInjectives F L

private theorem derivedExactCoefficientGammaIso_unit (M : CochainComplex.Plus C) :
    (u K).app ((Cc J).obj M) ≫ (d K).map ((u J).app M) ≫
        (derivedExactCoefficientGammaIso F J L K ψ).hom.app ((Q C).obj M) =
      (Q V).map ((mapCochainComplexPlusCompNatIso J K ψ).hom.app M) ≫
        (u L).app ((Cc F).obj M) ≫ (d L).map ((u F).app M) := by
  let A := (Q C).obj M
  let b := ((rightDerivedCompositionIsoOfExact J K).symm ≪≫ rightDerivedNatIso ψ).hom.app A
  let c := (rightDerivedCompositionIsoOfPreservesInjectives F L).hom.app A
  let x := (u K).app ((Cc J).obj M)
  let y := (d K).map ((u J).app M)
  let z := (Q V).map ((mapCochainComplexPlusCompNatIso J K ψ).hom.app M)
  let m := (u (F ⋙ L)).app M
  let p := (u L).app ((Cc F).obj M)
  let q := (d L).map ((u F).app M)
  have hb : x ≫ y ≫ b = z ≫ m :=
    rightDerivedCompNatIso_normalized J K ψ (fun _ => isIso_rightDerivedUnit_of_exact K _) M
  have hc : m ≫ c = p ≫ q := rightDerivedCompositionOfPreservesInjectives_unit_app F L M
  have h : (derivedExactCoefficientGammaIso F J L K ψ).hom.app A = b ≫ c := by
    simp only [derivedExactCoefficientGammaIso, b, c, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rw [h]
  calc
    _ = (x ≫ y ≫ b) ≫ c := by simp only [Category.assoc]; rfl
    _ = (z ≫ m) ≫ c := congrArg (· ≫ c) hb
    _ = _ := (Category.assoc z m c).trans (congrArg (z ≫ ·) hc)

private abbrev αd := derivedSectionsRelabelIso P J α
private abbrev βd := derivedSectionsRelabelIso S L β
private abbrev φd := derivedExactRectangleIso P F F S φ
private abbrev ψd := derivedExactCoefficientGammaIso F J L K ψ

private theorem atInjectiveModel
    (h : ∀ A : C, K.map (α.hom.app A) ≫ ψ.hom.app A =
      ψ.hom.app (P.obj A) ≫ L.map (φ.hom.app A) ≫ β.hom.app (F.obj A))
    (M : CochainComplex.Plus C) [∀ i, Injective (M.obj.X i)] :
    (d K).map ((αd P J α).hom.app ((Q C).obj M)) ≫ (ψd F J L K ψ).hom.app ((Q C).obj M) =
      (ψd F J L K ψ).hom.app ((d P).obj ((Q C).obj M)) ≫
        (d L).map ((φd P S F φ).hom.app ((Q C).obj M)) ≫
        (βd S L β).hom.app ((d F).obj ((Q C).obj M)) := by
  let A := (Q C).obj M
  let X := (Cc P).obj M
  let Y := (Cc F).obj M
  let Z := (Cc S).obj Y
  let Z' := (Cc F).obj X
  let RK := d K
  let RL := d L
  let RJ := d J
  let RF := d F
  let RS := d S
  let RP := d P
  let a := (αd P J α).hom
  let b := (βd S L β).hom
  let c := (φd P S F φ).hom
  let f := (ψd F J L K ψ).hom
  let p := (u P).app M
  let g := (u F).app M
  let a₀ := (mapCochainComplexPlusCompNatIso P J α).hom.app M
  let b₀ := (mapCochainComplexPlusCompNatIso S L β).hom.app Y
  let c₀ := (mapCochainComplexPlusCompNatIso P F φ).hom.app M
  let f₀ (R : CochainComplex.Plus C) := (mapCochainComplexPlusCompNatIso J K ψ).hom.app R
  let w := (u K).app ((Cc J).obj X) ≫ RK.map ((u J).app X) ≫ RK.map (RJ.map p)
  have hp (i : ℤ) : Injective (X.obj.X i) := by change Injective (P.obj (M.obj.X i)); infer_instance
  let : IsIso ((u K).app ((Cc J).obj X)) := isIso_rightDerivedUnit_of_exact K _
  let : IsIso ((u J).app X) := isIso_rightDerivedUnit_of_injective J _
  let : IsIso p := isIso_rightDerivedUnit_of_injective P _
  let : Epi w := by dsimp only [w]; infer_instance
  have hcochain : (Cc K).map a₀ ≫ f₀ M = f₀ X ≫ (Cc L).map c₀ ≫ b₀ := by
    apply (CochainComplex.Plus.ι V).map_injective
    apply HomologicalComplex.Hom.ext
    funext i
    change K.map (a₀.hom.f i) ≫ (f₀ M).hom.f i = (f₀ X).hom.f i ≫ L.map (c₀.hom.f i) ≫ b₀.hom.f i
    simp only [a₀, f₀, c₀, b₀, mapCochainComplexPlusCompNatIso_hom_f]
    exact h (M.obj.X i)
  have ha : (u J).app X ≫ RJ.map p ≫ a.app A = (Q E).map a₀ ≫ (u J).app M :=
    derivedSectionsRelabelIso_unit P J α M
  have hb : (u L).app Z ≫ RL.map ((u S).app Y) ≫ b.app ((Q D).obj Y) = (Q V).map b₀ ≫ (u L).app Y :=
    derivedSectionsRelabelIso_unit S L β Y
  have hc : (u F).app X ≫ RF.map p ≫ c.app A = (Q D).map c₀ ≫ (u S).app Y ≫ RS.map g :=
    derivedExactRectangleIso_unit P F F S φ M
  have hf (R : CochainComplex.Plus C) : (u K).app ((Cc J).obj R) ≫ RK.map ((u J).app R) ≫ f.app ((Q C).obj R) =
      (Q V).map (f₀ R) ≫ (u L).app ((Cc F).obj R) ≫ RL.map ((u F).app R) :=
    derivedExactCoefficientGammaIso_unit F J L K ψ R
  have nk : (u K).app ((Cc J).obj X) ≫ RK.map ((Q E).map a₀) =
      (Q V).map ((Cc K).map a₀) ≫ (u K).app ((Cc J).obj M) := ((u K).naturality a₀).symm
  have nl : (u L).app Z' ≫ RL.map ((Q D).map c₀) = (Q V).map ((Cc L).map c₀) ≫ (u L).app Z :=
    ((u L).naturality c₀).symm
  have nf : RK.map (RJ.map p) ≫ f.app (RP.obj A) = f.app ((Q C).obj X) ≫ RL.map (RF.map p) := f.naturality p
  have nb : RL.map (RS.map g) ≫ b.app (RF.obj A) = b.app ((Q D).obj Y) ≫ RL.map g := b.naturality g
  have hl : w ≫ RK.map (a.app A) ≫ f.app A =
      (Q V).map ((Cc K).map a₀ ≫ f₀ M) ≫ (u L).app Y ≫ RL.map g := by
    change ((u K).app ((Cc J).obj X) ≫ RK.map ((u J).app X) ≫ RK.map (RJ.map p)) ≫ _ = _
    calc
      _ = (u K).app ((Cc J).obj X) ≫ RK.map ((u J).app X ≫ RJ.map p ≫ a.app A) ≫ f.app A := by
        simp only [RK.map_comp, Category.assoc]
      _ = ((u K).app ((Cc J).obj X) ≫ RK.map ((Q E).map a₀)) ≫ RK.map ((u J).app M) ≫ f.app A := by
        rw [ha, RK.map_comp]; simp only [Category.assoc]
      _ = (Q V).map ((Cc K).map a₀) ≫ ((u K).app ((Cc J).obj M) ≫ RK.map ((u J).app M) ≫ f.app A) := by
        rw [nk]; simp only [Category.assoc]
      _ = _ := by rw [hf, (Q V).map_comp]; simp only [Category.assoc]; rfl
  have hr : w ≫ f.app (RP.obj A) ≫ RL.map (c.app A) ≫ b.app (RF.obj A) =
      (Q V).map (f₀ X ≫ (Cc L).map c₀ ≫ b₀) ≫ (u L).app Y ≫ RL.map g := by
    change ((u K).app ((Cc J).obj X) ≫ RK.map ((u J).app X) ≫ RK.map (RJ.map p)) ≫ _ = _
    calc
      _ = ((u K).app ((Cc J).obj X) ≫ RK.map ((u J).app X) ≫ f.app ((Q C).obj X)) ≫
          RL.map (RF.map p) ≫ RL.map (c.app A) ≫ b.app (RF.obj A) := by
        simpa only [Category.assoc] using congrArg (fun z => (u K).app ((Cc J).obj X) ≫ RK.map ((u J).app X) ≫
          z ≫ RL.map (c.app A) ≫ b.app (RF.obj A)) nf
      _ = (Q V).map (f₀ X) ≫ (u L).app Z' ≫ RL.map ((u F).app X ≫ RF.map p ≫ c.app A) ≫ b.app (RF.obj A) := by
        rw [hf, RL.map_comp, RL.map_comp]; simp only [Category.assoc]; rfl
      _ = (Q V).map (f₀ X) ≫ ((u L).app Z' ≫ RL.map ((Q D).map c₀)) ≫
          RL.map ((u S).app Y) ≫ (RL.map (RS.map g) ≫ b.app (RF.obj A)) := by
        rw [hc, RL.map_comp, RL.map_comp]; simp only [Category.assoc]
      _ = (Q V).map (f₀ X) ≫ (Q V).map ((Cc L).map c₀) ≫
          ((u L).app Z ≫ RL.map ((u S).app Y) ≫ b.app ((Q D).obj Y)) ≫ RL.map g := by
        rw [nl, nb]; simp only [Category.assoc]
      _ = _ := by rw [hb, (Q V).map_comp, (Q V).map_comp]; simp only [Category.assoc]
  apply (cancel_epi w).mp
  rw [hl, hr, hcochain]

/-- Changing coefficients on the derived global sections commutes with
the normalized geometric direct-image comparisons. -/
theorem derivedExactCoefficientGammaIso_square
    (h : ∀ A : C, K.map (α.hom.app A) ≫ ψ.hom.app A =
      ψ.hom.app (P.obj A) ≫ L.map (φ.hom.app A) ≫ β.hom.app (F.obj A))
    (A : DerivedCategory.Plus C) :
    (d K).map ((αd P J α).hom.app A) ≫ (ψd F J L K ψ).hom.app A =
      (ψd F J L K ψ).hom.app ((d P).obj A) ≫ (d L).map ((φd P S F φ).hom.app A) ≫
        (βd S L β).hom.app ((d F).obj A) := by
  let I := (InjectiveObject.ι C).mapCochainComplexPlus
  let U := Q C
  have : (I ⋙ U).EssSurj := (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions U
  let B := (I ⋙ U).objPreimage A
  let e := (I ⋙ U).objObjPreimageIso A
  let Src := (d P ⋙ d J) ⋙ d K
  let Tgt := d F ⋙ d L
  let a : Src ⟶ Tgt := Functor.whiskerRight (αd P J α).hom _ ≫ (ψd F J L K ψ).hom
  let b : Src ⟶ Tgt := (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (ψd F J L K ψ).hom ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (φd P S F φ).hom _ ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (βd S L β).hom
  have hb (X : DerivedCategory.Plus C) : b.app X =
      (ψd F J L K ψ).hom.app ((d P).obj X) ≫ (d L).map ((φd P S F φ).hom.app X) ≫
        (βd S L β).hom.app ((d F).obj X) := by
    simp only [b, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  have hB : a.app ((I ⋙ U).obj B) = b.app ((I ⋙ U).obj B) := by
    have (n : ℤ) : Injective ((I.obj B).obj.X n) := (B.obj.X n).property
    rw [hb]
    exact atInjectiveModel P S F J L K α β φ ψ h (I.obj B)
  let v := Src.mapIso e
  have hA : a.app A = b.app A := (cancel_epi v.hom).mp
    ((a.naturality e.hom).trans ((congrArg (· ≫ Tgt.map e.hom) hB).trans (b.naturality e.hom).symm))
  exact hA.trans (hb A)

#print axioms derivedExactCoefficientGammaIso_square

end

end MumfordUpstream.DerivedExactCoefficientGlobalSquare
