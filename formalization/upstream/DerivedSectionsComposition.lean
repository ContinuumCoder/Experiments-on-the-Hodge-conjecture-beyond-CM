import MumfordUpstream.DerivedPushforwardCoefficient

/-! Global sections of iterated derived images agree with global
sections of the derived image of the composite. -/

namespace MumfordUpstream.DerivedPushforwardCoefficient

open CategoryTheory
open Mumford.DeligneIntersectionComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {A B C V : Type*} [Category A] [Category B] [Category C] [Category V]
  [Abelian A] [Abelian B] [Abelian C] [Abelian V]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory V]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (P : A ⥤ B) (Q : B ⥤ C) (R : A ⥤ C) (F : C ⥤ V) (G : B ⥤ V) (H : A ⥤ V)
  [P.Additive] [Q.Additive] [R.Additive] [F.Additive] [G.Additive] [H.Additive]
  [P.PreservesInjectiveObjects] [Q.PreservesInjectiveObjects] [R.PreservesInjectiveObjects]
  (a : P ⋙ Q ≅ R) (b : Q ⋙ F ≅ G) (c : P ⋙ G ≅ H) (d : R ⋙ F ≅ H)

private abbrev q (D : Type*) [Category D] [Abelian D] [HasDerivedCategory D] :=
  DerivedCategory.Plus.Q (C := D)

theorem derivedPushSectionsIso_composition
    (h : ∀ x, F.map (a.hom.app x) ≫ d.hom.app x = b.hom.app (P.obj x) ≫ c.hom.app x)
    (X : DerivedCategory.Plus A) :
    F.rightDerivedFunctorPlus.map ((derivedPushSectionsIso P Q R a).hom.app X) ≫
      (derivedPushSectionsIso R F H d).hom.app X =
    (derivedPushSectionsIso Q F G b).hom.app (P.rightDerivedFunctorPlus.obj X) ≫
      (derivedPushSectionsIso P G H c).hom.app X := by
  let RF := F.rightDerivedFunctorPlus
  let RG := G.rightDerivedFunctorPlus
  let RP := P.rightDerivedFunctorPlus
  let RQ := Q.rightDerivedFunctorPlus
  let u := P.rightDerivedFunctorPlusUnit
  let v := Q.rightDerivedFunctorPlusUnit
  let z := F.rightDerivedFunctorPlusUnit
  let a' := (derivedPushSectionsIso P Q R a).hom
  let b' := (derivedPushSectionsIso Q F G b).hom
  let c' := (derivedPushSectionsIso P G H c).hom
  let d' := (derivedPushSectionsIso R F H d).hom
  let I := (InjectiveObject.ι A).mapCochainComplexPlus
  have : (I ⋙ q A).EssSurj :=
    (CochainComplex.Plus.localizerMorphism A).essSurj_of_hasRightResolutions (q A)
  let N := (I ⋙ q A).objPreimage X
  let M := I.obj N
  let E := (I ⋙ q A).objObjPreimageIso X
  let L := (q A).obj M
  let M₁ := P.mapCochainComplexPlus.obj M
  let M₂ := Q.mapCochainComplexPlus.obj M₁
  let α := (mapCochainComplexPlusCompNatIso P Q a).hom.app M
  let β := (mapCochainComplexPlusCompNatIso Q F b).hom.app M₁
  let γ := (mapCochainComplexPlusCompNatIso P G c).hom.app M
  let δ := (mapCochainComplexPlusCompNatIso R F d).hom.app M
  let w := z.app M₂ ≫ RF.map (v.app M₁ ≫ RQ.map (u.app M))
  have hi (i : ℤ) : Injective (M.obj.X i) := (N.obj.X i).property
  have hi₁ (i : ℤ) : Injective (M₁.obj.X i) := by change Injective (P.obj (M.obj.X i)); infer_instance
  have hi₂ (i : ℤ) : Injective (M₂.obj.X i) := by change Injective (Q.obj (M₁.obj.X i)); infer_instance
  letI : IsIso (u.app M) := isIso_rightDerivedUnit_of_injective P M
  letI : IsIso (v.app M₁) := isIso_rightDerivedUnit_of_injective Q M₁
  letI : IsIso (z.app M₂) := isIso_rightDerivedUnit_of_injective F M₂
  letI : Epi w := by dsimp only [w]; infer_instance
  have hC : F.mapCochainComplexPlus.map α ≫ δ = β ≫ γ := by
    apply (CochainComplex.Plus.ι V).map_injective
    apply HomologicalComplex.Hom.ext
    funext i
    change F.map (α.hom.f i) ≫ δ.hom.f i = β.hom.f i ≫ γ.hom.f i
    simp only [α,β,γ,δ,mapCochainComplexPlusCompNatIso_hom_f]
    exact h (M.obj.X i)
  have hL : w ≫ RF.map (a'.app L) ≫ d'.app L =
      (q V).map (F.mapCochainComplexPlus.map α ≫ δ) ≫ H.rightDerivedFunctorPlusUnit.app M := by
    have h₀ : v.app M₁ ≫ RQ.map (u.app M) ≫ a'.app L =
        (q C).map α ≫ R.rightDerivedFunctorPlusUnit.app M :=
      derivedPushSectionsIso_unit P Q R a M
    have h₁ : z.app (R.mapCochainComplexPlus.obj M) ≫ RF.map
        (R.rightDerivedFunctorPlusUnit.app M) ≫ d'.app L =
        (q V).map δ ≫ H.rightDerivedFunctorPlusUnit.app M :=
      derivedPushSectionsIso_unit R F H d M
    dsimp only [w]
    simp only [Category.assoc]
    rw [← RF.map_comp_assoc,Category.assoc,h₀,RF.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% ((z.naturality α).symm), h₁, (q V).map_comp, Category.assoc]
  have hR : w ≫ b'.app (RP.obj L) ≫ c'.app L =
      (q V).map (β ≫ γ) ≫ H.rightDerivedFunctorPlusUnit.app M := by
    have hn : RF.map (RQ.map (u.app M)) ≫ b'.app (RP.obj L) =
        b'.app ((q B).obj M₁) ≫ RG.map (u.app M) := b'.naturality (u.app M)
    have h₀ : z.app M₂ ≫ RF.map (v.app M₁) ≫ b'.app ((q B).obj M₁) =
        (q V).map β ≫ G.rightDerivedFunctorPlusUnit.app M₁ :=
      derivedPushSectionsIso_unit Q F G b M₁
    have h₁ : G.rightDerivedFunctorPlusUnit.app M₁ ≫ RG.map (u.app M) ≫ c'.app L =
        (q V).map γ ≫ H.rightDerivedFunctorPlusUnit.app M :=
      derivedPushSectionsIso_unit P G H c M
    dsimp only [w]
    rw [RF.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hn,reassoc_of% h₀,h₁,(q V).map_comp,Category.assoc]
  have hM : RF.map (a'.app L) ≫ d'.app L = b'.app (RP.obj L) ≫ c'.app L :=
    (cancel_epi w).mp (hL.trans ((congrArg (fun m => (q V).map m ≫
      H.rightDerivedFunctorPlusUnit.app M) hC).trans hR.symm))
  let Src := (RP ⋙ RQ) ⋙ RF
  let D := H.rightDerivedFunctorPlus
  let φ : Src ⟶ D := Functor.whiskerRight a' RF ≫ d'
  let ψ : Src ⟶ D := (Functor.associator RP RQ RF).hom ≫ Functor.whiskerLeft RP b' ≫ c'
  have hψ (Y : DerivedCategory.Plus A) : ψ.app Y = b'.app (RP.obj Y) ≫ c'.app Y := by
    simp [ψ]
    exact Category.id_comp _
  have hN : φ.app L = ψ.app L := hM.trans (hψ L).symm
  have hX : φ.app X = ψ.app X := (cancel_epi (Src.mapIso E).hom).mp
    ((φ.naturality E.hom).trans ((congrArg (· ≫ D.map E.hom) hN).trans (ψ.naturality E.hom).symm))
  exact hX.trans (hψ X)

#print axioms derivedPushSectionsIso_composition

end
end MumfordUpstream.DerivedPushforwardCoefficient
