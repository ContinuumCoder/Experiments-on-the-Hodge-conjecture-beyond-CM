import MumfordUpstream.DerivedCompositeShift

/-! The normalized right derivation of a natural isomorphism preserves
the ordinary shift of bounded-below complexes. -/

namespace MumfordUpstream.DerivedNatIsoShift

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream.DerivedShiftDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

local instance (priority := 2000) derivedNatIsoShiftInstance {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  Functor.instCommShiftPlusRightDerivedFunctorPlusInt F

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

private abbrev homologicalImageIso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :=
  F.mapCochainComplexPlusCompι ≪≫
    isoWhiskerLeft (CochainComplex.Plus.ι C) (NatIso.mapHomologicalComplex e (.up ℤ)) ≪≫
    G.mapCochainComplexPlusCompι.symm

def boundedCochainNatIso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus :=
  ((CochainComplex.Plus.fullyFaithfulι D).whiskeringRight (CochainComplex.Plus C)).preimageIso
    (homologicalImageIso e)

theorem boundedCochainNatIso_hom_f {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)
    (K : CochainComplex.Plus C) (i : ℤ) :
    ((boundedCochainNatIso e).hom.app K).hom.f i = e.hom.app (K.obj.X i) := by
  change 𝟙 _ ≫ e.hom.app (K.obj.X i) ≫ 𝟙 _ = _
  simp only [Category.id_comp,Category.comp_id]

theorem rightDerivedNatIso_unit {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)
    (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedNatIso e).hom.app (DerivedCategory.Plus.Q.obj K) =
    (DerivedCategory.Plus.Q (C := D)).map ((boundedCochainNatIso e).hom.app K) ≫
      G.rightDerivedFunctorPlusUnit.app K :=
  Functor.rightDerivedNatTrans_app F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
    (isoWhiskerRight (boundedCochainNatIso e) DerivedCategory.Plus.Q).hom K

theorem rightDerivedNatIso_commShift {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    NatTrans.CommShift (rightDerivedNatIso e).hom ℤ := by
  let ι := CochainComplex.Plus.ι C
  let j := CochainComplex.Plus.ι D
  let eC := homologicalImageIso e
  let W := (CochainComplex.Plus.fullyFaithfulι D).whiskeringRight (CochainComplex.Plus C)
  let e' := boundedCochainNatIso e
  let Q₀ := DerivedCategory.Plus.Q (C := C)
  let Q₁ := DerivedCategory.Plus.Q (C := D)
  let u := F.rightDerivedFunctorPlusUnit
  let v := G.rightDerivedFunctorPlusUnit
  let b := (rightDerivedNatIso e).hom
  have hu : u ≫ whiskerLeft Q₀ b = whiskerRight e'.hom Q₁ ≫ v := by
    apply NatTrans.ext
    funext K
    exact rightDerivedNatIso_unit e K
  let s := F.mapCochainComplexPlusCompι.hom
  let τ := e.hom.mapHomologicalComplex (.up ℤ)
  let t := ι.whiskerLeft τ
  let p := G.mapCochainComplexPlusCompι.inv
  let : NatTrans.CommShift s ℤ := inferInstanceAs (NatTrans.CommShift F.mapCochainComplexPlusCompι.hom ℤ)
  let : NatTrans.CommShift τ ℤ := inferInstanceAs (NatTrans.CommShift (e.hom.mapHomologicalComplex (.up ℤ)) ℤ)
  let : NatTrans.CommShift t ℤ := inferInstanceAs (NatTrans.CommShift (ι.whiskerLeft τ) ℤ)
  let : NatTrans.CommShift p ℤ := inferInstanceAs (NatTrans.CommShift G.mapCochainComplexPlusCompι.inv ℤ)
  let : NatTrans.CommShift eC.hom ℤ := by
    change NatTrans.CommShift (s ≫ t ≫ p) ℤ
    let : NatTrans.CommShift (t ≫ p) ℤ := NatTrans.CommShift.comp t p ℤ
    exact NatTrans.CommShift.comp s (t ≫ p) ℤ
  let : NatTrans.CommShift (whiskerRight e'.hom j) ℤ :=
    (show whiskerRight e'.hom j = eC.hom from W.map_preimage _).symm ▸ inferInstance
  let : NatTrans.CommShift e'.hom ℤ := commShift_of_faithful_whiskering e'.hom j
  let : NatTrans.CommShift (u ≫ whiskerLeft Q₀ b) ℤ := hu ▸ inferInstance
  apply commShift_of_normalizedUnit Q₀ _ _ _ u b
  intro r Z
  let I := (InjectiveObject.ι C).mapCochainComplexPlus
  have : (I ⋙ Q₀).EssSurj := (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions Q₀
  let K := (I ⋙ Q₀).objPreimage Z
  refine ⟨I.obj K,⟨(I ⋙ Q₀).objObjPreimageIso Z⟩,?_⟩
  have h (i : ℤ) : Injective (((I.obj K)⟦r⟧).obj.X i) := by
    let s := ((ι.commShiftIso r).app (I.obj K))
    let v₀ := (HomologicalComplex.eval C (.up ℤ) i).mapIso s
    have hI : Injective ((I.obj K).obj.X (i + r)) := (K.obj.X (i + r)).property
    exact Injective.of_iso v₀.symm hI
  let : IsIso (u.app ((I.obj K)⟦r⟧)) := isIso_rightDerivedUnit_of_injective F _
  infer_instance

#print axioms rightDerivedNatIso_commShift

end
end MumfordUpstream.DerivedNatIsoShift
