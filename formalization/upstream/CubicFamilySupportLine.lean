import MumfordUpstream.CubicFamilyOrientation
import MumfordUpstream.CubicRegularSupportLine

/-! The actual regular cohomology sheaves of the moving cubic complement
are the oriented support line in degree two and zero in other degrees. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace Topology
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.DerivedOpenSupport
open MumfordUpstream.RationalTopologicalDirectImage MumfordUpstream.RelativeCohomologyComparison
open MumfordUpstream.CubicRegularSupportLine MumfordUpstream.RationalOrientationSheaf
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.LocalStalkQuasiIso.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.RelativeCohomologyEq.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev C := ModuleCat.{0} ℚ
private abbrev UQ : C ⥤ AddCommGrpCat.{0} := forget₂ _ _
private abbrev U (q : CubicPlaneParameter) := cubicFamilyAmbientRegular q
private abbrev k (q : CubicPlaneParameter) := (U q).inclusion'
private abbrev i (q : CubicPlaneParameter) := cubicFamilyRegularClosedInclusion q
private abbrev R (q : CubicPlaneParameter) := TopCat.Sheaf.pullback C (k q)
private abbrev F (q : CubicPlaneParameter) := (rationalSheafPushforward (i q)).obj (constantRationalSheaf (cubicFamilyRegularTop q))

theorem cubicFamilyRelativeSheafStalk_isZero_off (q : CubicPlaneParameter) (n : ℕ) (x : ambientTop)
    (hx : x ∉ range (cubicFamilyClosedInclusion q)) :
    IsZero ((rationalStalkFunctor x).obj (cubicFamilyRelativeSheaf q n)) := by
  let S := range (cubicFamilyClosedInclusion q)
  let V : Opens ambientTop := cubicFamilyComplement q
  let P := relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) ambientTop Sᶜ n
  apply (cubicFamilyRelativeSheafStalkIso q n x).isZero_iff.mpr
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply _root_.subsingleton_of_forall_eq 0
  intro a
  obtain ⟨W,hW,hxW,b,rfl⟩ := P.exists_le_germ_eq a (show x ∈ V from hx)
  let c := (supportRelativePresheafIso ambientTop S n).app (op W)
  have hC := neighborhoodSupportRelativeCohomology_subsingleton ambientTop S n (W : Set ambientTop) (fun _ hy => hW hy)
  let c' : UQ.obj (P.obj (op W)) ⟶ _ := c.hom
  have hc : Function.Injective c' := (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hb : b = 0 := hc (@Subsingleton.elim _ hC (c' b) (c' 0))
  rw [hb]
  exact (P.germ W x hxW).hom.map_zero

private theorem mem_regularClosedInclusion_range (q : CubicPlaneParameter) (x : cubicFamilyAmbientRegularTop q) :
    x ∈ range (i q) ↔ x.val ∈ range (cubicFamilyClosedInclusion q) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  · rintro ⟨a,ha⟩
    have ha' : a ∈ cubicFamilyOpen q := by
      change a.val ∉ range (movingSectionAmbientPoint q.rows q.2)
      exact (show a.val = x.val from ha) ▸ x.property
    exact ⟨⟨a,ha'⟩,Subtype.ext ha⟩

private def familyRegularSourceRestriction (q : CubicPlaneParameter) :
    (R q).obj (constantRationalSheaf ambientTop) ⟶ F q :=
  (R q).map (constantSheafRestriction (i q ≫ k q)) ≫ (openPullbackPushforwardIso (U q) (F q)).hom

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))

/-- On the regular ambient open the degree-two relative rational sheaf is
the closed direct image of the constants, via the actual equation orientation. -/
def cubicFamilyRegularSupportLineIso : F q ≅ (R q).obj (cubicFamilyRelativeSheaf q 2) := by
  let o := cubicFamilyOrientationMap q
  apply moduleSheafLocalQuotientIso (familyRegularSourceRestriction q) ((R q).map o)
  intro x
  by_cases hx : x ∈ range (i q)
  · obtain ⟨a,rfl⟩ := hx
    let e := stalkRationalPullbackIso (k q) (i q a)
    have he : IsInducing (i q ≫ k q) := (U q).isOpenEmbedding.isInducing.comp
      (cubicFamilyRegularClosedInclusion_isClosedEmbedding q).isEmbedding.isInducing
    have h₁ := constantRestriction_stalk_isIso (i q ≫ k q) he a
    have h₂ := cubicFamilyOrientationMap_stalk_isIso q a.val (fun h => a.property (hJ h))
    apply Or.inl
    constructor
    · let s := rationalStalkFunctor (i q a)
      let g := (R q).map (constantSheafRestriction (i q ≫ k q))
      let b := openPullbackPushforwardIso (U q) (F q)
      letI : IsIso (s.map g) := (NatIso.isIso_map_iff e (constantSheafRestriction (i q ≫ k q))).mp h₁
      letI : IsIso (s.map b.hom) := inferInstance
      unfold familyRegularSourceRestriction
      rw [Functor.map_comp]
      change IsIso (s.map g ≫ s.map b.hom)
      infer_instance
    · exact (NatIso.isIso_map_iff e o).mp h₂
  · apply Or.inr
    exact ⟨closedPushforwardSheaf_stalk_isZero (i q) (cubicFamilyRegularClosedInclusion_isClosedEmbedding q) _ _ hx,
      ((stalkRationalPullbackIso (k q) x).app (cubicFamilyRelativeSheaf q 2)).isZero_iff.mp
        (cubicFamilyRelativeSheafStalk_isZero_off q 2 x.val (fun h => hx ((mem_regularClosedInclusion_range q x).mpr h)))⟩

include hJ in
theorem cubicFamilyRegularRelativeSheaf_isZero (n : ℕ) (hn : n ≠ 2) :
    IsZero ((R q).obj (cubicFamilyRelativeSheaf q n)) := by
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
  intro x
  apply ((stalkRationalPullbackIso (k q) x).app (cubicFamilyRelativeSheaf q n)).isZero_iff.mp
  by_cases hx : x ∈ range (i q)
  · obtain ⟨a,rfl⟩ := hx
    exact (cubicFamilyRelativeSheafStalkIso q n a.val.val).isZero_iff.mpr
      (cubicFamilyRelativeCohomologyStalk_isZero q a.val (fun h => a.property (hJ h)) n hn)
  · exact cubicFamilyRelativeSheafStalk_isZero_off q n x.val (fun h => hx ((mem_regularClosedInclusion_range q x).mpr h))

#print axioms cubicFamilyRegularSupportLineIso
#print axioms cubicFamilyRegularRelativeSheaf_isZero

end

end MumfordUpstream.CubicAmbientTopology
