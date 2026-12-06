import MumfordUpstream.RelativeSheafRationalComplex
import MumfordUpstream.FlasqueSectionTruncation
import MumfordUpstream.CochainExtensionComposition
import MumfordUpstream.ExactHomologyComposition

/-! The cochain coefficient square on the genuine relative groups
is preserved by passing to derived global supported cohomology. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Sheaf
open MumfordUpstream.FlasqueSectionTruncation
open MumfordUpstream.ExactHomologyComposition
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev U (K : Type) [Field K] : ModuleCat.{0} K ⥤ Ab := forget₂ _ _
private abbrev E := ComplexShape.embeddingUpNat
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev F (K : Type) [Field K] := (U K).mapHomologicalComplex (.up ℕ)

local instance supportDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance groupsDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev R (X : TopCat.{0}) (n : ℤ) :=
  (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n
private abbrev V (X : TopCat.{0}) (O : Opens X) := relativeOpenSubspace (O : Set X) (⊤ : Opens X)
private abbrev c (K : Type) [Field K] (X : TopCat.{0}) (O : Opens X) :=
  relativeSingularCochains (ModuleCat.of K K) (TopCat.of (⊤ : Opens X)) (V X O)

private abbrev extendedSupport (K : Type) [Field K] (X : TopCat.{0}) (O : Opens X) : CochainComplex.Plus (A X) :=
  ⟨(additiveSingularSupport X O K).extend E,⟨0,inferInstance⟩⟩

/-- The bounded-below derived supported singular model. -/
abbrev derivedSingularSupport (K : Type) [Field K] (X : TopCat.{0}) (O : Opens X) :=
  (Q X).obj (extendedSupport K X O)

private abbrev coefficient (X : TopCat.{0}) (O : Opens X) : extendedSupport ℚ X O ⟶ extendedSupport ℂ X O :=
  ⟨extendMap (additiveSingularSupportCoefficient X O) E⟩

/-- Change of coefficients on the actual derived supported complexes. -/
abbrev derivedSingularSupportCoefficient (X : TopCat.{0}) (O : Opens X) := (Q X).map (coefficient X O)

private theorem extendedSupport_flasque (X : TopCat.{0}) [MetrizableSpace X] (O : Opens X)
    (K : Type) [Field K] (n : ℤ) : ((extendedSupport K X O).obj.X n).IsFlasque := by
  apply FlasqueExtendNat.TopCat.extendNat_term_isFlasque
  intro m
  exact additiveSingularSupport_flasque X O K m

private def sectionToNat (X : TopCat.{0}) [MetrizableSpace X] (O : Opens X)
    (K : Type) [Field K] (n : ℕ) :
    (R X (n : ℤ)).obj (derivedSingularSupport K X O) ≅
      (((Γ X).mapHomologicalComplex (.up ℕ)).obj (additiveSingularSupport X O K)).homology n :=
  sectionComparison X (extendedSupport K X O) n 0 (extendedSupport_flasque X O K) ≪≫
    homologyMapIso (mapExtendCanonicalIso (Γ X) (additiveSingularSupport X O K) E) (n : ℤ) ≪≫
    ((((Γ X).mapHomologicalComplex (.up ℕ)).obj (additiveSingularSupport X O K)).extendHomologyIso E
      (j := n) rfl)

/-- The additive derived comparison with the cohomology of the supported
sections of the original nonnegative complex. -/
abbrev additiveSupportSectionComparison := sectionToNat

/-- The additive comparison reads the actual global sections unit before
identifying the integer and nonnegative homology groups. -/
theorem additiveSupportSectionComparison_unit (X : TopCat.{0}) [MetrizableSpace X] (O : Opens X)
    (K : Type) [Field K] (n : ℕ) :
    let u := (Γ X).rightDerivedFunctorPlusUnit.app (extendedSupport K X O)
    let h := DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
    let A := ((Γ X).mapHomologicalComplex (.up ℕ)).obj (additiveSingularSupport X O K)
    h.map u ≫ (additiveSupportSectionComparison X O K n).hom =
      (DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).hom.app
        ((Γ X).mapCochainComplexPlus.obj (extendedSupport K X O)).obj ≫
      homologyMap (mapExtendCanonicalIso (Γ X) (additiveSingularSupport X O K) E).hom (n : ℤ) ≫
      (A.extendHomologyIso E (j := n) rfl).hom := by
  intro u h A
  let hu := MumfordUpstream.CubicSupportBetti.globalUnit_isIso_of_flasque
    (extendedSupport K X O) 0 (extendedSupport_flasque X O K)
  let i := @asIso _ _ _ _ u hu
  let v := (DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).hom.app
      ((Γ X).mapCochainComplexPlus.obj (extendedSupport K X O)).obj ≫
    homologyMap (mapExtendCanonicalIso (Γ X) (additiveSingularSupport X O K) E).hom (n : ℤ) ≫
    (A.extendHomologyIso E (j := n) rfl).hom
  have hi : u ≫ i.inv = 𝟙 _ := i.hom_inv_id
  have hh : h.map u ≫ h.map i.inv = 𝟙 _ :=
    (h.map_comp u i.inv).symm.trans ((congrArg h.map hi).trans (h.map_id _))
  calc
    _ = (h.map u ≫ h.map i.inv) ≫ v := by
      simp only [additiveSupportSectionComparison,sectionToNat,sectionComparison,Iso.trans_hom,
        Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
      rfl
    _ = v := (congrArg (· ≫ v) hh).trans (Category.id_comp _)

/-- Global support hypercohomology reads the relative cochains of the
top open with exactly the comparison induced by sheafification. -/
def relativeAdditiveCochainsToDerivedSupport (X : TopCat.{0}) [MetrizableSpace X] (O : Opens X)
    (K : Type) [Field K] [CharZero K] (n : ℕ) : ((F K).obj (c K X O)).homology n ≅
      (R X (n : ℤ)).obj (derivedSingularSupport K X O) := by
  let f := relativeToAdditiveSupport X O ⊤ K
  let : QuasiIso f := relativeToAdditiveSupport_quasiIso X O ⊤ K
  exact asIso (homologyMap f n) ≪≫ (sectionToNat X O K n).symm

private theorem sectionToNat_coefficient (X : TopCat.{0}) [MetrizableSpace X] (O : Opens X) (n : ℕ) :
    (R X (n : ℤ)).map (derivedSingularSupportCoefficient X O) ≫ (sectionToNat X O ℂ n).hom =
      (sectionToNat X O ℚ n).hom ≫ homologyMap
        (((Γ X).mapHomologicalComplex (.up ℕ)).map (additiveSingularSupportCoefficient X O)) n := by
  let d := coefficient X O
  let J := (Γ X).rightDerivedFunctorPlus
  let Qₐ := DerivedCategory.Plus.Q (C := Ab)
  let H := DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
  let M := (Γ X).mapCochainComplexPlus
  let b := (DerivedCategory.homologyFunctorFactors Ab (n : ℤ))
  let f := additiveSingularSupportCoefficient X O
  let u₀ := (Γ X).rightDerivedFunctorPlusUnit.app (extendedSupport ℚ X O)
  let u₁ := (Γ X).rightDerivedFunctorPlusUnit.app (extendedSupport ℂ X O)
  let : IsIso u₀ := MumfordUpstream.CubicSupportBetti.globalUnit_isIso_of_flasque _ 0 (extendedSupport_flasque X O ℚ)
  let : IsIso u₁ := MumfordUpstream.CubicSupportBetti.globalUnit_isIso_of_flasque _ 0 (extendedSupport_flasque X O ℂ)
  have hu : J.map ((Q X).map d) ≫ inv u₁ = inv u₀ ≫ Qₐ.map (M.map d) := by
    apply (cancel_epi u₀).mp
    have h : Qₐ.map (M.map d) ≫ u₁ = u₀ ≫ J.map ((Q X).map d) :=
      (Γ X).rightDerivedFunctorPlusUnit.naturality d
    rw [← Category.assoc,← h,Category.assoc,IsIso.hom_inv_id,Category.comp_id,IsIso.hom_inv_id_assoc]
  let k₀ := (sectionComparison X (extendedSupport ℚ X O) n 0 (extendedSupport_flasque X O ℚ)).hom
  let k₁ := (sectionComparison X (extendedSupport ℂ X O) n 0 (extendedSupport_flasque X O ℂ)).hom
  let g := (R X (n : ℤ)).map (derivedSingularSupportCoefficient X O)
  let φ := (M.map d).hom
  have hk : g ≫ k₁ = k₀ ≫ homologyMap φ (n : ℤ) := by
    have hb : H.map (Qₐ.map (M.map d)) ≫ b.hom.app _ = b.hom.app _ ≫ homologyMap φ (n : ℤ) :=
      b.hom.naturality φ
    change H.map (J.map ((Q X).map d)) ≫ (H.map (inv u₁) ≫ b.hom.app _) =
      (H.map (inv u₀) ≫ b.hom.app _) ≫ homologyMap φ (n : ℤ)
    rw [← H.map_comp_assoc,hu,H.map_comp_assoc,hb,Category.assoc]
    rfl
  let a (K : Type) [Field K] := (mapExtendCanonicalIso (Γ X) (additiveSingularSupport X O K) E).hom
  let c (K : Type) [Field K] := (((Γ X).mapHomologicalComplex (.up ℕ)).obj (additiveSingularSupport X O K)).extendHomologyIso E
    (j := n) (j' := (n : ℤ)) rfl
  let φ' := ((Γ X).mapHomologicalComplex (.up ℕ)).map f
  have hn := mapExtendCanonicalIso_naturality (Γ X) (additiveSingularSupport X O ℚ) E f
  have hn' : homologyMap φ (n : ℤ) ≫ homologyMap (a ℂ) (n : ℤ) =
      homologyMap (a ℚ) (n : ℤ) ≫ homologyMap (extendMap φ' E) (n : ℤ) := by
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun m => homologyMap m (n : ℤ)) hn
  have he : homologyMap (extendMap φ' E) (n : ℤ) ≫ (c ℂ).hom = (c ℚ).hom ≫ homologyMap φ' n :=
    HomologicalComplex.extendHomologyIso_hom_naturality φ' E (j := n) (j' := (n : ℤ)) rfl
  change g ≫ (k₁ ≫ homologyMap (a ℂ) (n : ℤ) ≫ (c ℂ).hom) =
    (k₀ ≫ homologyMap (a ℚ) (n : ℤ) ≫ (c ℚ).hom) ≫ homologyMap φ' n
  simp only [Category.assoc]
  rw [reassoc_of% hk,reassoc_of% hn',he]

/-- The derived readout preserves the coefficient map on the same
relative cochain class. -/
theorem relativeAdditiveCochainsToDerivedSupport_coefficient (X : TopCat.{0}) [MetrizableSpace X]
    (O : Opens X) (n : ℕ) :
    (relativeAdditiveCochainsToDerivedSupport X O ℚ n).hom ≫ (R X (n : ℤ)).map (derivedSingularSupportCoefficient X O) =
      homologyMap ((F ℚ).map (rationalToComplexRelativeCochains (TopCat.of (⊤ : Opens X)) (V X O))) n ≫
        (relativeAdditiveCochainsToDerivedSupport X O ℂ n).hom := by
  let a := sectionToNat X O ℚ n
  let b := sectionToNat X O ℂ n
  let Ksec (K : Type) [Field K] := ((Γ X).mapHomologicalComplex (.up ℕ)).obj (additiveSingularSupport X O K)
  let x : (F ℚ).obj (c ℚ X O) ⟶ Ksec ℚ := relativeToAdditiveSupport X O ⊤ ℚ
  let y : (F ℂ).obj (c ℂ X O) ⟶ Ksec ℂ := relativeToAdditiveSupport X O ⊤ ℂ
  let m : Ksec ℚ ⟶ Ksec ℂ := ((Γ X).mapHomologicalComplex (.up ℕ)).map (additiveSingularSupportCoefficient X O)
  let r : (F ℚ).obj (c ℚ X O) ⟶ (F ℂ).obj (c ℂ X O) :=
    (F ℚ).map (rationalToComplexRelativeCochains (TopCat.of (⊤ : Opens X)) (V X O))
  apply (cancel_mono b.hom).mp
  change (homologyMap x n ≫ a.inv) ≫ (R X (n : ℤ)).map (derivedSingularSupportCoefficient X O) ≫ b.hom =
    (homologyMap r n ≫ homologyMap y n ≫ b.inv) ≫ b.hom
  have hb : (R X (n : ℤ)).map (derivedSingularSupportCoefficient X O) ≫ b.hom = a.hom ≫ homologyMap m n :=
    sectionToNat_coefficient X O n
  have hr : homologyMap x n ≫ homologyMap m n = homologyMap r n ≫ homologyMap y n := by
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun f => homologyMap f n) (additiveSupport_coefficient X O ⊤)
  simp only [Category.assoc,hb,a.inv_hom_id_assoc,b.inv_hom_id,hr]
  exact congrArg (homologyMap r n ≫ ·) (Category.comp_id (homologyMap y n)).symm

private theorem relativeOrdinaryToAdditive_coefficient (X : TopCat.{0}) (V : Set X) (n : ℕ) :
    (U ℚ).map (rationalToComplexRelativeCohomology X V n) ≫
      ((relativeSingularCochains (ModuleCat.of ℂ ℂ) X V).sc n |>.mapHomologyIso (U ℂ)).inv =
    ((relativeSingularCochains (ModuleCat.of ℚ ℚ) X V).sc n |>.mapHomologyIso (U ℚ)).inv ≫
      homologyMap ((F ℚ).map (rationalToComplexRelativeCochains X V)) n := by
  let f := rationalToComplexRelativeCochains X V
  let S := (relativeSingularCochains (ModuleCat.of ℂ ℂ) X V).sc n
  let Uc : ModuleCat.{0} ℂ ⥤ Ab := restrictToRational ⋙ U ℚ
  let a := (S.map restrictToRational).mapHomologyIso (U ℚ)
  let b := S.mapHomologyIso restrictToRational
  let c := S.mapHomologyIso Uc
  let e := ((relativeSingularCochains (ModuleCat.of ℚ ℚ) X V).sc n).mapHomologyIso (U ℚ)
  have h : c.hom = a.hom ≫ (U ℚ).map b.hom := mapHomologyIso_comp S restrictToRational (U ℚ)
  have hf : homologyMap ((F ℚ).map f) n ≫ a.hom = e.hom ≫ (U ℚ).map (homologyMap f n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor (ModuleCat.{0} ℚ) (.up ℕ) n).map f) (U ℚ)
  let d : (U ℚ).obj (relativeSingularCohomology (ModuleCat.of ℚ ℚ) X V n) ⟶ Uc.obj S.homology :=
    (U ℚ).map (homologyMap f n ≫ b.hom)
  change d ≫ c.inv = e.inv ≫ homologyMap ((F ℚ).map f) n
  apply (cancel_mono c.hom).mp
  rw [Category.assoc,c.inv_hom_id,Category.comp_id,Category.assoc,h,
    reassoc_of% hf,e.inv_hom_id_assoc,← (U ℚ).map_comp]

/-- In the ordinary relative Betti groups the derived supported
coefficient change agrees with the literal coefficient inclusion. -/
def relativeBettiToDerivedSingularSupport (X : TopCat.{0}) [MetrizableSpace X] (O : Opens X)
    (K : Type) [Field K] [CharZero K] (n : ℕ) : (U K).obj ((c K X O).homology n) ≅
      (R X (n : ℤ)).obj (derivedSingularSupport K X O) :=
  ((c K X O).sc n |>.mapHomologyIso (U K)).symm ≪≫ relativeAdditiveCochainsToDerivedSupport X O K n

theorem relativeBettiToDerivedSingularSupport_coefficient (X : TopCat.{0}) [MetrizableSpace X] (O : Opens X) (n : ℕ) :
    (relativeBettiToDerivedSingularSupport X O ℚ n).hom ≫ (R X (n : ℤ)).map (derivedSingularSupportCoefficient X O) =
      (U ℚ).map (rationalToComplexRelativeCohomology (TopCat.of (⊤ : Opens X)) (V X O) n) ≫
        (relativeBettiToDerivedSingularSupport X O ℂ n).hom := by
  let a := ((c ℚ X O).sc n |>.mapHomologyIso (U ℚ)).inv
  let b := ((c ℂ X O).sc n |>.mapHomologyIso (U ℂ)).inv
  let m := (relativeAdditiveCochainsToDerivedSupport X O ℂ n).hom
  let k := (U ℚ).map (rationalToComplexRelativeCohomology (TopCat.of (⊤ : Opens X)) (V X O) n)
  let f : (F ℚ).obj (c ℚ X O) ⟶ (F ℂ).obj (c ℂ X O) :=
    (F ℚ).map (rationalToComplexRelativeCochains (TopCat.of (⊤ : Opens X)) (V X O))
  change (a ≫ (relativeAdditiveCochainsToDerivedSupport X O ℚ n).hom) ≫ _ = k ≫ b ≫ m
  rw [Category.assoc,relativeAdditiveCochainsToDerivedSupport_coefficient]
  change a ≫ homologyMap f n ≫ m = _
  have h : k ≫ b = a ≫ homologyMap f n :=
    relativeOrdinaryToAdditive_coefficient (TopCat.of (⊤ : Opens X)) (V X O) n
  rw [← Category.assoc,← h,Category.assoc]

#print axioms relativeAdditiveCochainsToDerivedSupport_coefficient
#print axioms relativeBettiToDerivedSingularSupport_coefficient

end
end MumfordUpstream.RelativeSheafRationalComplex
