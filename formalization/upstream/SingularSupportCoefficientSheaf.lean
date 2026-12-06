import MumfordUpstream.SingularSupportCoefficientDerived
import MumfordUpstream.SectionCohomologyNaturality

/-! The literal relative coefficient map determines the same local
support class in the cohomology sheaf. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory HomologicalComplex TopologicalSpace Opposite
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open MumfordUpstream.SectionCohomologyNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev F (K : Type) [Field K] :=
  (forget₂ (ModuleCat.{0} K) Ab).mapHomologicalComplex (.up ℕ)
private abbrev emb := ComplexShape.embeddingUpNat
private abbrev E (X : TopCat.{0}) (W : Opens X) := supportEvaluation X W
private abbrev Y (X : TopCat.{0}) (O : Opens X) (K : Type) [Field K] := additiveSingularSupport X O K
private abbrev Z (X : TopCat.{0}) (O : Opens X) (K : Type) [Field K] := (Y X O K).extend emb
private abbrev V (X : TopCat.{0}) (O W : Opens X) := relativeOpenSubspace (O : Set X) W
private abbrev A (X : TopCat.{0}) (O W : Opens X) (K : Type) [Field K] :=
  (F K).obj (relativeSingularCochains (ModuleCat.of K K) (TopCat.of W) (V X O W))

private def extendSectionIso (X : TopCat.{0}) (O W : Opens X) (K : Type) [Field K] (n : ℕ) :
    (((E X W).mapHomologicalComplex (.up ℤ)).obj (Z X O K)).homology (n : ℤ) ≅
      (((E X W).mapHomologicalComplex (.up ℕ)).obj (Y X O K)).homology n :=
  homologyMapIso (mapExtendCanonicalIso (E X W) (Y X O K) emb) (n : ℤ) ≪≫
    ((((E X W).mapHomologicalComplex (.up ℕ)).obj (Y X O K)).extendHomologyIso emb (j := n) rfl)

/-- Read a relative class on an actual open in the cohomology sheaf of
the additive supported singular model. -/
def relativeCochainClassToSupportSheaf (X : TopCat.{0}) (O W : Opens X) (K : Type) [Field K] (n : ℕ) :
    (A X O W K).homology n ⟶ ((Z X O K).homology (n : ℤ)).presheaf.obj (op W) :=
  homologyMap (relativeToAdditiveSupport X O W K) n ≫ (extendSectionIso X O W K n).inv ≫
    sectionCohomologyToSheafSection X (Z X O K) (n : ℤ) W

private abbrev k (X : TopCat.{0}) (O : Opens X) := additiveSingularSupportCoefficient X O

theorem relativeCochainClassToSupportSheaf_coefficient (X : TopCat.{0}) (O W : Opens X) (n : ℕ) :
    relativeCochainClassToSupportSheaf X O W ℚ n ≫
        (homologyMap (extendMap (k X O) emb) (n : ℤ)).hom.app (op W) =
      homologyMap ((F ℚ).map (rationalToComplexRelativeCochains (TopCat.of W) (V X O W))) n ≫
        relativeCochainClassToSupportSheaf X O W ℂ n := by
  let a := extendSectionIso X O W ℚ n
  let b := extendSectionIso X O W ℂ n
  let J := E X W
  let f := k X O
  let F' := J.mapHomologicalComplex (.up ℕ)
  let m := homologyMap ((J.mapHomologicalComplex (.up ℤ)).map (extendMap f emb)) (n : ℤ)
  let d := homologyMap (F'.map f) n
  let q := homologyMap (relativeToAdditiveSupport X O W ℚ) n
  let c := homologyMap (relativeToAdditiveSupport X O W ℂ) n
  let p : (A X O W ℚ).homology n ⟶ (A X O W ℂ).homology n :=
    homologyMap ((F ℚ).map (rationalToComplexRelativeCochains (TopCat.of W) (V X O W))) n
  let u := sectionCohomologyToSheafSection X (Z X O ℚ) (n : ℤ) W
  let v := sectionCohomologyToSheafSection X (Z X O ℂ) (n : ℤ) W
  let h := (homologyMap (extendMap f emb) (n : ℤ)).hom.app (op W)
  have hu : m ≫ v = u ≫ h := sectionCohomologyToSheafSection_naturality X (extendMap f emb) (n : ℤ) W
  have ha : m ≫ b.hom = a.hom ≫ d := by
    let B (K : Type) [Field K] := (mapExtendCanonicalIso J (Y X O K) emb).hom
    let C (K : Type) [Field K] := ((F'.obj (Y X O K)).extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl).hom
    have hh : m ≫ homologyMap (B ℂ) (n : ℤ) = homologyMap (B ℚ) (n : ℤ) ≫
        homologyMap (extendMap (F'.map f) emb) (n : ℤ) := by
      rw [← homologyMap_comp,← homologyMap_comp]
      exact congrArg (fun u => homologyMap u (n : ℤ)) (mapExtendCanonicalIso_naturality J (Y X O ℚ) emb f)
    have hh' : homologyMap (extendMap (F'.map f) emb) (n : ℤ) ≫ C ℂ = C ℚ ≫ d :=
      extendHomologyIso_hom_naturality (F'.map f) emb (j := n) (j' := (n : ℤ)) rfl
    change m ≫ (homologyMap (B ℂ) (n : ℤ) ≫ C ℂ) = (homologyMap (B ℚ) (n : ℤ) ≫ C ℚ) ≫ d
    rw [← Category.assoc,hh,Category.assoc,hh',Category.assoc]
  have hb : a.inv ≫ m = d ≫ b.inv := by
    apply (cancel_mono b.hom).mp
    rw [Category.assoc,ha,a.inv_hom_id_assoc,Category.assoc,b.inv_hom_id,Category.comp_id]
  have hs : q ≫ d = p ≫ c := by
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun u => homologyMap u n) (additiveSupport_coefficient X O W)
  change (q ≫ a.inv ≫ u) ≫ h = p ≫ c ≫ b.inv ≫ v
  simp only [Category.assoc]
  rw [← hu,reassoc_of% hb,reassoc_of% hs]

#print axioms relativeCochainClassToSupportSheaf_coefficient

end
end MumfordUpstream.RelativeSheafRationalComplex
