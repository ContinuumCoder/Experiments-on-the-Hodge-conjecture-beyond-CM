import MumfordUpstream.ComplexSupportInjective
import MumfordUpstream.BoundedBelowShortExactTriangle

/-! The ordinary localization triangle for complex coefficients in
the normalized injective model. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace HomologicalComplex TopCat.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 40000

private abbrev A (X : TopCat.{0}) := X.Sheaf AddCommGrpCat.{0}
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev I (X : TopCat.{0}) := complexConstantInjectiveComplex X
local instance supportAdditive (X : TopCat.{0}) (U : Opens X) :
    (sheafSectionsSupportedOutside X U).Additive where
  map_add {F G} f g := by
    let H := sheafSectionsSupportedOutside X U
    let i : H.obj G ⟶ G := kernel.ι ((toOpenRestrictionPushforward X U).app G)
    let : Mono i := by
      change Mono (kernel.ι ((toOpenRestrictionPushforward X U).app G))
      infer_instance
    apply (cancel_mono i).1
    rw [Preadditive.add_comp]
    simp [H,i,sheafSectionsSupportedOutside,Preadditive.comp_add] <;> rfl

private abbrev L (X : TopCat.{0}) (U : Opens X) :=
  DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionComplexShortComplex X U (I X)

private def Iplus (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨I X, ⟨0,complexConstantInjectiveComplex_isStrictlyGE X⟩⟩

def relativeSupportComplex (X : TopCat.{0}) (U : Opens X) :
    CochainComplex.Plus (A X) :=
  (sheafSectionsSupportedOutside X U).mapCochainComplexPlus.obj (Iplus X)

#check relativeSupportComplex

private def liftSequence {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    (S : ShortComplex (CochainComplex C ℤ))
    (h₁ : S.X₁.IsStrictlyGE 0) (h₂ : S.X₂.IsStrictlyGE 0) (h₃ : S.X₃.IsStrictlyGE 0) :
    ShortComplex (CochainComplex.Plus C) := by
  let X₁ : CochainComplex.Plus C := ⟨S.X₁,⟨0,h₁⟩⟩
  let X₂ : CochainComplex.Plus C := ⟨S.X₂,⟨0,h₂⟩⟩
  let X₃ : CochainComplex.Plus C := ⟨S.X₃,⟨0,h₃⟩⟩
  let f : X₁ ⟶ X₂ := ⟨S.f⟩
  let g : X₂ ⟶ X₃ := ⟨S.g⟩
  exact ShortComplex.mk f g ((CochainComplex.Plus.ι C).map_injective S.zero)

private theorem liftSequence_map {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    (S : ShortComplex (CochainComplex C ℤ))
    (h₁ : S.X₁.IsStrictlyGE 0) (h₂ : S.X₂.IsStrictlyGE 0) (h₃ : S.X₃.IsStrictlyGE 0) :
    (liftSequence S h₁ h₂ h₃).map (CochainComplex.Plus.ι C) = S := by
  cases S
  rfl

private theorem liftSequence_shortExact {C : Type*} [Category C] [Abelian C]
    (S : ShortComplex (CochainComplex C ℤ)) (hs : S.ShortExact)
    (h₁ : S.X₁.IsStrictlyGE 0) (h₂ : S.X₂.IsStrictlyGE 0) (h₃ : S.X₃.IsStrictlyGE 0) :
    ((liftSequence S h₁ h₂ h₃).map (CochainComplex.Plus.ι C)).ShortExact :=
  Eq.mpr (congrArg ShortComplex.ShortExact (liftSequence_map S h₁ h₂ h₃)) hs

private theorem supportBound (X : TopCat.{0}) (U : Opens X) :
    (L X U).X₁.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE
    (((sheafSectionsSupportedOutside X U).mapHomologicalComplex (.up ℤ)).obj (I X)) 0
  infer_instance

private theorem restrictionBound (X : TopCat.{0}) (U : Opens X) :
    (L X U).X₃.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE
    (((openRestrictionPushforward X U).mapHomologicalComplex (.up ℤ)).obj (I X)) 0
  infer_instance

private def liftSequenceData {C : Type*} [Category C] [Abelian C]
    (S : ShortComplex (CochainComplex C ℤ)) (hs : S.ShortExact)
    (h₁ : S.X₁.IsStrictlyGE 0) (h₂ : S.X₂.IsStrictlyGE 0) (h₃ : S.X₃.IsStrictlyGE 0) :
    {P : ShortComplex (CochainComplex.Plus C) // (P.map (CochainComplex.Plus.ι C)).ShortExact} :=
  ⟨liftSequence S h₁ h₂ h₃, liftSequence_shortExact S hs h₁ h₂ h₃⟩

private def sequenceData (X : TopCat.{0}) (U : Opens X) :=
  liftSequenceData (L X U) (supportedInjectiveResolutionShortExact X U)
    (supportBound X U) (complexConstantInjectiveComplex_isStrictlyGE X) (restrictionBound X U)

private abbrev sequence (X : TopCat.{0}) (U : Opens X) := (sequenceData X U).val
private abbrev sequence_shortExact (X : TopCat.{0}) (U : Opens X) := (sequenceData X U).property

/-- The actual bounded-below short exact sequence of supported,
ambient, and open injective cochains. -/
abbrev ordinaryLocalizationCochainSequence (X : TopCat.{0}) (U : Opens X) := sequence X U

abbrev ordinaryLocalizationCochainSequence_shortExact := @sequence_shortExact

#check ordinaryLocalizationCochainSequence_shortExact

private abbrev T (X : TopCat.{0}) (U : Opens X) :=
  (MumfordUpstream.BoundedBelowShortExactTriangle.triangle (sequence X U)
    (sequence_shortExact X U)).rotate

private abbrev arrowComparison := @additiveLocalizationArrowIso

private def localizationTriangleOfArrowIso {C : Type*} [Category C] [HasShift C ℤ]
    (T : Triangle C) {A B : C} (f : A ⟶ B) (e : Arrow.mk T.mor₁ ≅ Arrow.mk f) :
    Triangle C :=
  Triangle.mk f (e.inv.right ≫ T.mor₂) (T.mor₃ ≫ e.hom.left⟦(1 : ℤ)⟧')

private theorem localizationTriangleOfArrowIso_distinguished {C : Type*} [Category C]
    [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [HasZeroObject C] [Pretriangulated C]
    (T : Triangle C) (hd : T ∈ distTriang C) {A B : C} (f : A ⟶ B)
    (e : Arrow.mk T.mor₁ ≅ Arrow.mk f) :
    localizationTriangleOfArrowIso T f e ∈ distTriang C := by
  let S := localizationTriangleOfArrowIso T f e
  let a := (Arrow.leftFunc (C := C)).mapIso e
  let b := (Arrow.rightFunc (C := C)).mapIso e
  refine isomorphic_distinguished T hd S (Triangle.isoMk T S a b (Iso.refl _) ?_ ?_ ?_).symm
  · exact e.hom.w.symm
  · change T.mor₂ ≫ 𝟙 _ = b.hom ≫ b.inv ≫ T.mor₂
    exact (Category.comp_id _).trans
      (show b.hom ≫ b.inv ≫ T.mor₂ = T.mor₂ from b.hom_inv_id_assoc T.mor₂).symm
  · change T.mor₃ ≫ a.hom⟦(1 : ℤ)⟧' = 𝟙 _ ≫ T.mor₃ ≫ a.hom⟦(1 : ℤ)⟧'
    rw [Category.id_comp]

/-- The first arrow is the actual restriction from constant coefficients
to the derived complement. The third object is the shifted support complex. -/
def ordinaryLocalizationTriangle (X : TopCat.{0}) (U : Opens X) :
    Triangle (DerivedCategory.Plus (A X)) :=
  localizationTriangleOfArrowIso (T X U) (additiveDerivedConstantRestriction X U) (arrowComparison X U)

theorem ordinaryLocalizationTriangle_obj₃ (X : TopCat.{0}) (U : Opens X) :
    (ordinaryLocalizationTriangle X U).obj₃ = ((Q X).obj (relativeSupportComplex X U))⟦(1 : ℤ)⟧ := rfl

#check ordinaryLocalizationTriangle_obj₃

theorem ordinaryLocalizationTriangle_mor₂ (X : TopCat.{0}) (U : Opens X) :
    (ordinaryLocalizationTriangle X U).mor₂ = (additiveLocalizationArrowIso X U).inv.right ≫
      (MumfordUpstream.BoundedBelowShortExactTriangle.triangle (ordinaryLocalizationCochainSequence X U)
        (ordinaryLocalizationCochainSequence_shortExact X U)).mor₃ := rfl

#check ordinaryLocalizationTriangle_mor₂

theorem ordinaryLocalizationTriangle_distinguished (X : TopCat.{0}) (U : Opens X) :
    ordinaryLocalizationTriangle X U ∈ distTriang (DerivedCategory.Plus (A X)) := by
  have ht : T X U ∈ distTriang _ := rot_of_distTriang _
    (MumfordUpstream.BoundedBelowShortExactTriangle.triangle_distinguished (sequence X U)
      (sequence_shortExact X U))
  exact localizationTriangleOfArrowIso_distinguished (T X U) ht
    (additiveDerivedConstantRestriction X U) (arrowComparison X U)

open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone in
/-- Read the normalized ordinary localization boundary as the positive
inclusion into the cone of the literal ambient injective restriction. -/
theorem ordinaryLocalizationBoundary_toPositiveCone (X : TopCat.{0}) (U : Opens X) :
    let J := DerivedCategory.Plus.ι (C := A X)
    let q := DerivedCategory.Q (C := A X)
    let e := DerivedCategory.Plus.QCompιIso (A X)
    let R := L X U
    let K := relativeSupportComplex X U
    J.map (ordinaryLocalizationTriangle X U).mor₂ ≫
      (J.commShiftIso (1 : ℤ)).hom.app ((Q X).obj K) ≫
      (e.hom.app K)⟦(1 : ℤ)⟧' ≫ (q.commShiftIso (1 : ℤ)).inv.app R.X₁ ≫
      q.map (shiftedLiftShortComplex R) =
    J.map (arrowComparison X U).inv.right ≫ e.hom.app (sequence X U).X₃ ≫
      q.map (CochainComplex.mappingCone.inr R.g) := by
  intro J q e R K
  let S := sequence X U
  let r := (arrowComparison X U).inv.right
  let a := (MumfordUpstream.BoundedBelowShortExactTriangle.triangle S (sequence_shortExact X U)).mor₃
  let b := (J.commShiftIso (1 : ℤ)).hom.app ((Q X).obj K) ≫
    (e.hom.app K)⟦(1 : ℤ)⟧' ≫ (q.commShiftIso (1 : ℤ)).inv.app R.X₁ ≫
    q.map (shiftedLiftShortComplex R)
  change J.map (r ≫ a) ≫ b = _
  have h := MumfordUpstream.BoundedBelowShortExactTriangle.triangleConnecting_toPositiveCone S (sequence_shortExact X U)
  exact (congrArg (· ≫ b) (J.map_comp r a)).trans
    ((Category.assoc _ _ _).trans (congrArg (J.map r ≫ ·) h))

#print axioms ordinaryLocalizationTriangle_distinguished
#print axioms ordinaryLocalizationBoundary_toPositiveCone

end
end MumfordUpstream.ComplexSupportInjective

