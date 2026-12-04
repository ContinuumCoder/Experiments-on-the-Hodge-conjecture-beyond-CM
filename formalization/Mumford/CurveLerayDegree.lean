import Mumford.CurveAffineVanishing

/-!
# The degree-one Leray term in general degree

This supplies the same native Leray comparison in total degree three as
in degree five. The equations for the adjacent degrees are left explicit
so that the relative Gysin twist can be applied to the appropriate term.
-/

namespace Mumford.CurveLerayDegree

open CategoryTheory Limits Functor Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveAffineVanishing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) Coeff).isRightAdjoint

local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).IsTriangulated := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.IsTriangulated
  infer_instance

private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)

private abbrev lower {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :=
  ((t S).truncLT n).obj (directImageConstant f)

private abbrev slice {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :=
  ((t S).truncGE (n - 1)).obj (lower f n)

/-- A genuine rational higher direct image of the constant sheaf. -/
abbrev directImageSheafAt {X S : TopCat.{0}} (f : X ⟶ S) (m : ℤ) : RationalSheaves S :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) m).obj (directImageConstant f)

private def sliceSheafIso {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n - 1)).obj (slice f n) ≅
      directImageSheafAt f (n - 1) := by
  let H := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n - 1)
  let T := ((t S).triangleLTGE (n - 1)).obj (lower f n)
  have hT : T ∈ distTriang _ := (t S).triangleLTGE_distinguished _ _
  have ht₀ : T.obj₁.IsLE ((n - 1) - 1) := by
    change (((t S).truncLT (n - 1)).obj (lower f n)).IsLE ((n - 1) - 1)
    infer_instance
  have ht₁ : (T.obj₁⟦(1 : ℤ)⟧).IsLE ((n - 1) - 2) :=
    (t S).isLE_shift T.obj₁ ((n - 1) - 1) 1 ((n - 1) - 2) (by omega)
  have hπ : IsIso (H.map T.mor₂) := homology_second_isIso_of_vanish H T hT
    (DerivedCategory.Plus.isZero_homology_of_isLE _ ((n - 1) - 1) (n - 1) (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isLE _ ((n - 1) - 2) (n - 1) (by omega))
  let U := ((t S).triangleLTGE n).obj (directImageConstant f)
  have hU : U ∈ distTriang _ := (t S).triangleLTGE_distinguished _ _
  have hu : U.obj₃.IsGE n := by
    change (((t S).truncGE n).obj (directImageConstant f)).IsGE n
    infer_instance
  have hu₀ : U.invRotate.obj₁.IsGE (n + 1) := (t S).isGE_shift U.obj₃ n (-1) (n + 1) (by omega)
  have hu₁ : (U.invRotate.obj₁⟦(1 : ℤ)⟧).IsGE n := (t S).isGE_shift U.invRotate.obj₁ (n + 1) 1 n (by omega)
  have hi : IsIso (H.map U.mor₁) := homology_second_isIso_of_vanish H U.invRotate
    (inv_rot_of_distTriang _ hU)
    (DerivedCategory.Plus.isZero_homology_of_isGE _ (n + 1) (n - 1) (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isGE _ n (n - 1) (by omega))
  exact (asIso (H.map T.mor₂)).symm ≪≫ asIso (H.map U.mor₁)

/-- The native (H^1(S,R^{n-1}f_*mathbb Q)) identifies with the first
Leray term when the preceding tail has the two indicated vanishings. -/
def degreeOneLowerIso {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ)
    (h₀ : IsZero ((rationalHypercohomology S (n : ℤ)).obj (lowerDirectImageTailAt f n)))
    (h₁ : IsZero ((rationalHypercohomology S ((n : ℤ) + 1)).obj (lowerDirectImageTailAt f n))) :
    rationalSheafCohomology S 1 (directImageSheafAt f ((n : ℤ) - 1)) ≅
      (rationalHypercohomology S (n : ℤ)).obj (lower f n) := by
  let q : ℤ := n
  let T := ((t S).triangleLTGE (q - 1)).obj (lower f q)
  let Γ := derivedRationalGlobalSections S
  let B := Γ.mapTriangle.obj T
  have hB := Γ.map_distinguished _ ((t S).triangleLTGE_distinguished (q - 1) (lower f q))
  let H := DerivedCategory.Plus.homologyFunctor Coeff q
  have hv : IsZero (H.obj (B.obj₁⟦(1 : ℤ)⟧)) := h₁.of_iso
    (((DerivedCategory.Plus.homologyFunctor Coeff 0).shiftIso (1 : ℤ) q (q + 1) (by omega)).app B.obj₁)
  have hp : IsIso (H.map B.mor₂) := homology_second_isIso_of_vanish H B hB h₀ hv
  have hL : (lower f q).IsLE (q - 1) := by dsimp [lower]; infer_instance
  let e := singleDegreeIso (slice f q) (q - 1) ≪≫
    (DerivedCategory.Plus.singleFunctor (RationalSheaves S) (q - 1)).mapIso (sliceSheafIso f q)
  exact (asIso (H.map B.mor₂) ≪≫ (rationalHypercohomology S q).mapIso e ≪≫
    degreeOfSheafPlacedIso S (directImageSheafAt f (q - 1)) (q - 1) q 1 (by omega)).symm

#print axioms degreeOneLowerIso

end

end Mumford.CurveLerayDegree
