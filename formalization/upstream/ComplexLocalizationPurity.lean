import MumfordUpstream.ComplexLocalizationTriangle
import MumfordUpstream.ComplexRelativeSupportSheaf
import MumfordUpstream.ComplexSingularSupportDerived
import Mumford.SingleDegreeNormalization

/-! The ordinary localization cone for a smooth complex divisor is
concentrated in degree one. -/

namespace MumfordUpstream.ComplexLocalizationPurity

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.CurveDerivedPushforward Mumford.SingleDegreeNormalization
open MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.ComplexRelativeSupportSheaf
open MumfordUpstream.ComplexSingularSupportDerived
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev S (X : TopCat.{0}) := X.Sheaf Ab
private abbrev coeff := ModuleCat.of ℂ ℂ
private abbrev K := supportedSingularSheafComplex coeff
private abbrev B (X : TopCat.{0}) (U : Opens X) := (relativeSupportComplex X U).obj

local instance supportDerived (X : TopCat.{0}) : HasDerivedCategory (S X) :=
  HasDerivedCategory.standard _

local instance supportForgetZero (X : TopCat.{0}) : (sheafForget X).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev H (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (S X) n

/-- The degree-one localization cone cohomology is the actual
degree-two cohomology sheaf of the supported injective complex. -/
def ordinaryLocalizationDegreeOneIso (X : TopCat.{0}) (U : Opens X) :
    (H X 1).obj (ordinaryLocalizationTriangle X U).obj₃ ≅ (B X U).homology 2 :=
  (((H X 0).shiftIso (1 : ℤ) 1 2 (by decide)).app
    ((Q X).obj (relativeSupportComplex X U))) ≪≫
      (DerivedCategory.homologyFunctorFactors (S X) 2).app (B X U)

/-- The oriented identification is normalized by the prescribed
isomorphism on the actual degree-two support cohomology. -/
def ordinaryLocalizationOrientationIso (X : TopCat.{0}) (U : Opens X) (L : S X)
    [(ordinaryLocalizationTriangle X U).obj₃.IsLE 1]
    [(ordinaryLocalizationTriangle X U).obj₃.IsGE 1]
    (e : (B X U).homology 2 ≅ L) :
    (ordinaryLocalizationTriangle X U).obj₃ ≅ (DerivedCategory.Plus.singleFunctor (S X) 1).obj L :=
  singleDegreeIso (ordinaryLocalizationTriangle X U).obj₃ 1 ≪≫
    (DerivedCategory.Plus.singleFunctor (S X) 1).mapIso (ordinaryLocalizationDegreeOneIso X U ≪≫ e)

theorem ordinaryLocalizationOrientationIso_normalized (X : TopCat.{0}) (U : Opens X) (L : S X)
    [(ordinaryLocalizationTriangle X U).obj₃.IsLE 1]
    [(ordinaryLocalizationTriangle X U).obj₃.IsGE 1]
    (e : (B X U).homology 2 ≅ L) :
    (H X 1).map (ordinaryLocalizationOrientationIso X U L e).hom ≫
      (singleCohomologyIso (S X) 1).hom.app L =
        (ordinaryLocalizationDegreeOneIso X U ≪≫ e).hom := by
  let K := (ordinaryLocalizationTriangle X U).obj₃
  let a := ordinaryLocalizationDegreeOneIso X U ≪≫ e
  let F := DerivedCategory.Plus.singleFunctor (S X) 1
  let G := H X 1
  let E := singleCohomologyIso (S X) 1
  have ha : G.map (F.map a.hom) ≫ E.hom.app L = E.hom.app (G.obj K) ≫ a.hom :=
    E.hom.naturality a.hom
  change G.map ((singleDegreeIso K 1).hom ≫ F.map a.hom) ≫ E.hom.app L = a.hom
  rw [G.map_comp,Category.assoc,ha,← Category.assoc,
    singleDegreeIso_homology_normalized K 1,Category.id_comp]

private instance supportGEZero (X : TopCat.{0}) (U : Opens X) : (B X U).IsStrictlyGE 0 := by
  let F := sheafSectionsSupportedOutside X U
  change CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj
    (complexConstantInjectiveComplex X)) 0
  infer_instance

variable {M : Type} (X : TopCat.{0}) [MetrizableSpace X]
    (f : M → X) (U : Opens X) (hU : (U : Set X) = (Set.range f)ᶜ)
    (N : ∀ x : M, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nonempty (ImmersionNormalPair E ℂ f x))

variable (compare : ∀ n : ℕ,
    (sheafForget X).obj ((K X U).homology n) ≅ (B X U).homology (n : ℤ))

include hU N compare in
private theorem ordinaryRelative_homology_isZero (n : ℤ) (hn : n ≠ 2) :
    IsZero ((H X n).obj ((Q X).obj (relativeSupportComplex X U))) := by
  let J := B X U
  let : J.IsStrictlyGE 0 := supportGEZero X U
  let : (sheafForget X).PreservesZeroMorphisms := supportForgetZero X
  let e : ((H X n).obj ((Q X).obj (relativeSupportComplex X U))) ≅ J.homology n :=
    (DerivedCategory.homologyFunctorFactors (S X) n).app J
  apply e.isZero_iff.mpr
  by_cases h : 0 ≤ n
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (compare m).isZero_iff.mp ((sheafForget X).map_isZero
      (relativeSupportSheaf_isZero_of_normalCharts f U hU N m (by exact_mod_cast hn)))
  · exact (HomologicalComplex.ExactAt.of_isZero
      (CochainComplex.isZero_of_isStrictlyGE J 0 n (by omega))).isZero_homology

include hU N compare in
private theorem ordinaryLocalizationCone_isLE_of_normalCharts :
    (ordinaryLocalizationTriangle X U).obj₃.IsLE 1 := by
  let R := (Q X).obj (relativeSupportComplex X U)
  have hR : R.IsLE 2 := (R.isLE_ι_obj_iff 2).1 ((DerivedCategory.isLE_iff _ _).2
    (fun n hn => ordinaryRelative_homology_isZero X f U hU N compare n (by omega)))
  let t := DerivedCategory.Plus.TStructure.t (C := S X)
  let : R.IsLE 2 := hR
  exact t.isLE_shift R 2 1 1 (by decide)

include hU N compare in
private theorem ordinaryLocalizationCone_isGE_of_normalCharts :
    (ordinaryLocalizationTriangle X U).obj₃.IsGE 1 := by
  let R := (Q X).obj (relativeSupportComplex X U)
  have hR : R.IsGE 2 := (R.isGE_ι_obj_iff 2).1 ((DerivedCategory.isGE_iff _ _).2
    (fun n hn => ordinaryRelative_homology_isZero X f U hU N compare n (by omega)))
  let t := DerivedCategory.Plus.TStructure.t (C := S X)
  let : R.IsGE 2 := hR
  exact t.isGE_shift R 2 1 1 (by decide)

variable [StronglyLocallyContractibleSpace X] in
include hU N in
theorem ordinaryLocalizationCone_pure_of_normalCharts :
    (ordinaryLocalizationTriangle X U).obj₃.IsLE 1 ∧
      (ordinaryLocalizationTriangle X U).obj₃.IsGE 1 :=
  ⟨ordinaryLocalizationCone_isLE_of_normalCharts X f U hU N (complexSingularSupportedCohomologyIso X U),
    ordinaryLocalizationCone_isGE_of_normalCharts X f U hU N (complexSingularSupportedCohomologyIso X U)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (N₀ : ∀ y : M, Nonempty (ImmersionNormalPair E ℂ f y))

include hU N₀ compare in
theorem ordinaryLocalizationCone_isLE : (ordinaryLocalizationTriangle X U).obj₃.IsLE 1 :=
  ordinaryLocalizationCone_isLE_of_normalCharts X f U hU
    (fun y => ⟨E,inferInstance,inferInstance,N₀ y⟩) compare

include hU N₀ compare in
theorem ordinaryLocalizationCone_isGE : (ordinaryLocalizationTriangle X U).obj₃.IsGE 1 :=
  ordinaryLocalizationCone_isGE_of_normalCharts X f U hU
    (fun y => ⟨E,inferInstance,inferInstance,N₀ y⟩) compare

variable [StronglyLocallyContractibleSpace X] in
include hU N₀ in
theorem ordinaryLocalizationCone_pure_for_normal_line :
    (ordinaryLocalizationTriangle X U).obj₃.IsLE 1 ∧
      (ordinaryLocalizationTriangle X U).obj₃.IsGE 1 :=
  ordinaryLocalizationCone_pure_of_normalCharts X f U hU
    (fun y => ⟨E,inferInstance,inferInstance,N₀ y⟩)

#print axioms ordinaryLocalizationCone_isLE
#print axioms ordinaryLocalizationCone_isGE
#print axioms ordinaryLocalizationOrientationIso_normalized
#print axioms ordinaryLocalizationCone_pure_for_normal_line

end
end MumfordUpstream.ComplexLocalizationPurity

