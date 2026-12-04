import Mumford.DeligneIntersectionBoundary
import Mumford.DerivedOpenSupport

/-! # Point restrictions of the ambient cohomology with supports -/

namespace Mumford.DerivedOpenSupport

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex

noncomputable section

local instance pointHasSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance pointSheafHasDerivedCategory (X : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

local instance pointModuleHasDerivedCategory : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

local instance pointPushforwardAdditive {X Y : TopCat.{0}} (j : X ⟶ Y) :
    (rationalSheafPushforward j).Additive where
  map_add := by
    intro A B f g
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

private abbrev H (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) n

/-- In degree `n > 1`, the connecting map identifies the degree-`n` supported
cohomology sheaf with the preceding cohomology sheaf of the open direct image. -/
def localComplementToSupportIso {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) (hn : 1 < n) :
    (H X (n - 1)).obj (untruncatedDeligneComplex j) ≅ (H X n).obj (rationalSupportSheafComplex j) := by
  let A := constantRationalComplex X
  have : A.IsLE 0 := inferInstanceAs
    (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf X)).IsLE 0)
  let F := DerivedCategory.Plus.ι (C := RationalSheaves X)
  let T := F.mapTriangle.obj (openSupportSheafTriangle j).triangle
  have hT : T ∈ distTriang _ := F.map_distinguished _ (openSupportSheafTriangle j).distinguished
  have h : n - 1 + 1 = n := by omega
  let f : (H X (n - 1)).obj (untruncatedDeligneComplex j) ⟶ (H X n).obj (rationalSupportSheafComplex j) :=
    DerivedCategory.HomologySequence.δ T (n - 1) n h
  have h₀ := DerivedCategory.Plus.isZero_homology_of_isLE A 0 (n - 1) (by omega)
  have h₁ := DerivedCategory.Plus.isZero_homology_of_isLE A 0 n (by omega)
  have : Mono f := (DerivedCategory.HomologySequence.exact₃ T hT (n - 1) n h).mono_g (h₀.eq_of_src _ _)
  have : Epi f := (DerivedCategory.HomologySequence.exact₁ T hT (n - 1) n h).epi_f (h₁.eq_of_tgt _ _)
  have : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

/-- The genuine point of the ambient complement direct image associated to
the supported cohomology degree `n`. -/
def ambientComplementPoint {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) (x : X) : ModuleCat.{0} ℚ :=
  (rationalStalkFunctor x).obj ((H X (n - 1)).obj (untruncatedDeligneComplex j))

/-- Restrict an actual supported cohomology class to the actual ambient-complement stalk.
The map uses the edge homomorphism and the inverse of the localization boundary. -/
def supportCohomologyToAmbientPoint {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) (hn : 1 < n) (x : X) : rationalCohomologyWithSupport j hj n ⟶ ambientComplementPoint j n x :=
  (supportHypercohomologyIso j hj n).inv ≫ hypercohomologyToCohomologySheaf X (rationalSupportSheafComplex j) n ≫
  rationalGlobalSectionsGerm ((H X n).obj (rationalSupportSheafComplex j)) x ≫
  ((rationalStalkFunctor x).mapIso (localComplementToSupportIso j n hn)).inv

/-- These ambient point groups vanish outside the closed support. -/
theorem ambientComplementPoint_isZero_over_open {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (n : ℤ) (hn : 1 < n) (x : U) :
    IsZero (ambientComplementPoint j n (j x)) :=
  positiveDirectImageStalk_isZero j hj.isInducing x (n - 1) (by omega)

end

end Mumford.DerivedOpenSupport
