import Mumford.CurveLerayDegree

/-!
# Leray filtration under a degree shift

A degree-shifted morphism of actual derived coefficient complexes carries
the first Leray step to the first Leray step in the shifted degree.
The construction uses the factorization through the native lower
truncation and applies derived sections to that factorization.
-/

namespace Mumford.CurveLerayShift

open CategoryTheory Limits Functor Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex
open Mumford.CurveDerivedPushforward Mumford.DerivedOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) Coeff).isRightAdjoint

local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

local instance {U X : TopCat.{0}} (j : U ⟶ X) : (rationalSheafPushforward j).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    rfl

local instance {U X : TopCat.{0}} (j : U ⟶ X) : (derivedRationalPushforward j).CommShift ℤ := by
  change (rationalSheafPushforward j).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

variable {S : TopCat.{0}}

private abbrev D := DerivedCategory.Plus (RationalSheaves S)
private abbrev t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n

/-- The natural degree-shift comparison for actual rational hypercohomology. -/
def hypercohomologyShiftIso (S : TopCat.{0}) (a n k : ℤ) (h : a + n = k) :
    shiftFunctor (D (S := S)) a ⋙ H S n ≅ H S k :=
  let F := derivedRationalGlobalSections S
  let G := DerivedCategory.Plus.homologyFunctor Coeff n
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (F.commShiftIso a) G ≪≫ (Functor.associator _ _ _) ≪≫
    isoWhiskerLeft F ((DerivedCategory.Plus.homologyFunctor Coeff 0).shiftIso a n k h)

/-- The first Leray step map for a derived coefficient complex on the base. -/
def firstStepInclusion (K : D (S := S)) (n : ℤ) :
    (H S n).obj (((t (S := S)).truncLT n).obj K) ⟶ (H S n).obj K :=
  (H S n).map (((t (S := S)).truncLTι n).app K)

/-- A map into degree shifted hypercohomology, from an actual morphism
of derived complexes. -/
def shiftedCohomologyMap {K L : D (S := S)} (r n : ℤ) (u : K⟦-r⟧ ⟶ L) :
    (H S n).obj K ⟶ (H S (n + r)).obj L :=
  (hypercohomologyShiftIso S (-r) (n + r) n (by omega)).inv.app K ≫ (H S (n + r)).map u

private def lowerFactor {K L : D (S := S)} (r n : ℤ) (u : K⟦-r⟧ ⟶ L) :
    (((t (S := S)).truncLT n).obj K)⟦-r⟧ ⟶ (((t (S := S)).truncLT (n + r)).obj L) := by
  let T := (t (S := S))
  let A := (T.truncLT n).obj K
  let : A.IsLE (n - 1) := by dsimp [A]; infer_instance
  let : (A⟦-r⟧).IsLE (n + r - 1) := T.isLE_shift A (n - 1) (-r) (n + r - 1) (by omega)
  exact T.liftTruncLT (((T.truncLTι n).app K)⟦-r⟧' ≫ u) (n + r - 1) (n + r) (by omega)

private theorem lowerFactor_normalized {K L : D (S := S)} (r n : ℤ) (u : K⟦-r⟧ ⟶ L) :
    lowerFactor r n u ≫ ((t (S := S)).truncLTι (n + r)).app L =
      (((t (S := S)).truncLTι n).app K)⟦-r⟧' ≫ u := by
  let T := (t (S := S))
  let A := (T.truncLT n).obj K
  let : A.IsLE (n - 1) := by dsimp [A]; infer_instance
  let : (A⟦-r⟧).IsLE (n + r - 1) := T.isLE_shift A (n - 1) (-r) (n + r - 1) (by omega)
  exact T.liftTruncLT_ι _ (n + r - 1) (n + r) (by omega)

/-- The map on the first Leray step, before applying its inclusion into
total cohomology. -/
def shiftedFirstStepMap {K L : D (S := S)} (r n : ℤ) (u : K⟦-r⟧ ⟶ L) :
    (H S n).obj (((t (S := S)).truncLT n).obj K) ⟶
      (H S (n + r)).obj (((t (S := S)).truncLT (n + r)).obj L) :=
  shiftedCohomologyMap r n (lowerFactor r n u)

/-- A derived degree-two divisor map (or any other degree shift) respects
the first Leray step by an exact square of rational cohomology maps. -/
theorem firstStep_shiftedCohomologyMap {K L : D (S := S)} (r n : ℤ) (u : K⟦-r⟧ ⟶ L) :
    firstStepInclusion K n ≫ shiftedCohomologyMap r n u =
      shiftedFirstStepMap r n u ≫ firstStepInclusion L (n + r) := by
  let e := hypercohomologyShiftIso S (-r) (n + r) n (by omega)
  let A := ((t (S := S)).truncLT n).obj K
  let B := ((t (S := S)).truncLT (n + r)).obj L
  let i : A ⟶ K := ((t (S := S)).truncLTι n).app K
  let j : B ⟶ L := ((t (S := S)).truncLTι (n + r)).app L
  let F := H S (n + r)
  let v := lowerFactor r n u
  have he : (H S n).map i ≫ e.inv.app K = e.inv.app A ≫ F.map (i⟦-r⟧') := e.inv.naturality i
  have hv : v ≫ j = i⟦-r⟧' ≫ u := lowerFactor_normalized r n u
  change (H S n).map i ≫ e.inv.app K ≫ F.map u =
    (e.inv.app A ≫ F.map v) ≫ F.map j
  calc
    _ = ((H S n).map i ≫ e.inv.app K) ≫ F.map u := (Category.assoc _ _ _).symm
    _ = (e.inv.app A ≫ F.map (i⟦-r⟧')) ≫ F.map u := congrArg (· ≫ F.map u) he
    _ = e.inv.app A ≫ F.map (i⟦-r⟧' ≫ u) := by rw [F.map_comp, Category.assoc]
    _ = e.inv.app A ≫ F.map (v ≫ j) := congrArg (fun k => e.inv.app A ≫ F.map k) hv.symm
    _ = _ := by rw [F.map_comp, Category.assoc]

/-- Derived direct images compose on the actual topological sites. -/
def directImageCompositionIso {E X S : TopCat.{0}} (i : E ⟶ X) (f : X ⟶ S) :
    derivedRationalPushforward (i ≫ f) ≅ derivedRationalPushforward i ⋙ derivedRationalPushforward f := by
  let : (rationalSheafPushforward i).PreservesInjectiveObjects := rationalPushforward_preservesInjectives i
  exact (Mumford.DeligneIntersectionComplex.rightDerivedNatIso (rationalSheafPushforwardCompIso i f)).symm ≪≫
    rightDerivedCompositionIsoOfPreservesInjectives (rationalSheafPushforward i) (rationalSheafPushforward f)

/-- The derived morphism on the base obtained from a native supported
orientation comparison followed by forgetting support. -/
def supportedDirectImageMap {E X S U : TopCat.{0}} (i : E ⟶ X) (f : X ⟶ S) (j : U ⟶ X)
    (r : ℤ)
    (orientation : ((derivedRationalPushforward i).obj (constantRationalComplex E))⟦-r⟧ ≅
      rationalSupportSheafComplex j) :
    (directImageConstant (i ≫ f))⟦-r⟧ ⟶ directImageConstant f :=
  let G := derivedRationalPushforward f
  let A := (derivedRationalPushforward i).obj (constantRationalComplex E)
  (((shiftFunctor _ (-r)).mapIso ((directImageCompositionIso i f).app (constantRationalComplex E))).hom) ≫
    (G.commShiftIso (-r)).inv.app A ≫
      G.map (orientation.hom ≫ (openSupportSheafTriangle j).triangle.mor₁)

/-- The supported map on the base respects the first Leray step. Its
orientation input is an actual isomorphism of derived rational sheaves. -/
theorem firstStep_supportedDirectImageMap {E X S U : TopCat.{0}} (i : E ⟶ X) (f : X ⟶ S) (j : U ⟶ X)
    (r n : ℤ)
    (orientation : ((derivedRationalPushforward i).obj (constantRationalComplex E))⟦-r⟧ ≅
      rationalSupportSheafComplex j) :
    let u := supportedDirectImageMap i f j r orientation
    firstStepInclusion (directImageConstant (i ≫ f)) n ≫ shiftedCohomologyMap r n u =
      shiftedFirstStepMap r n u ≫ firstStepInclusion (directImageConstant f) (n + r) :=
  firstStep_shiftedCohomologyMap r n (supportedDirectImageMap i f j r orientation)

#print axioms firstStep_shiftedCohomologyMap
#print axioms firstStep_supportedDirectImageMap

end

end Mumford.CurveLerayShift
