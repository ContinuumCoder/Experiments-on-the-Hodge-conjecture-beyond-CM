import MumfordUpstream.CubicRegularProjectiveResolution
import MumfordUpstream.CubicAlgebraicRegularIHSign
import MumfordUpstream.ProjectiveIntersectionHodgeRestriction
import MumfordUpstream.ProjectiveOpenInteriorPairing

/-! On a projective resolution of the regular cubic, each odd
compact-support extension has a Hodge representative after ordinary
restriction. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford (rationalOddPart oddRestrictionQuotient exists_odd_lift_of_mem_range)
open Mumford.Betti Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev pt := schemeComplexPointsFunctor.obj
private abbrev res {X Y : CS} (f : X ⟶ Y) :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) 4).hom

private theorem res_comp {X Y Z : CS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res (f ≫ g) = (res f).comp (res g) := by
  simp only [res,Functor.map_comp,Functor.singularCohomologyPullback_comp,ModuleCat.hom_comp]

private theorem res_square {X : CS} (s : X ⟶ X) (hs : s ≫ s = 𝟙 X) :
    (res s).comp (res s) = LinearMap.id := by
  rw [← res_comp,hs]
  unfold res
  rw [schemeComplexPointsFunctor.map_id,Functor.singularCohomologyPullback_id]
  rfl

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
    range (movingSectionAmbientPoint q.rows q.2))

private abbrev U := movingCubicRegularOver q hJ
private abbrev jIH := cubicIH4ToAlgebraicRegularBetti q hJ
private abbrev t := movingCubicRegularAlgebraicSign q hJ

/-- Diagonal intersection Hodge classes that occur in compact Betti
restriction admit diagonal lifts on the compact model of the regular cubic. -/
def SaitoRegularCubicHodgeRestriction (H : AbsoluteIntersectionHodgeReadout) : Prop :=
  ∀ (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
      range (movingSectionAmbientPoint q.rows q.2)),
    IsIntegral (cubicFamilyAlgebraicOver (coefficients q.rows q.2)).left →
    ∀ (W : Variety), W.complexDimension = 4 →
      ∀ (u : U q hJ ⟶ W.toOver) [IsOpenImmersion u.left],
        (res u).range ⊓ (((cubicFamilyHodgeOfSaito H q).hodgeClasses 2).map (jIH q hJ).hom) ≤
          (W.rationalHodgeClasses 2).map (res u)

/-- The usual Saito restriction and Deligne strict lifting imply the
restricted comparison for the actual compact models. -/
theorem saitoRegularCubicHodgeRestriction_of_smoothWeights
    (H : AbsoluteIntersectionHodgeReadout) (D : DeligneSmoothWeightFour)
    (saito : SaitoProjectiveIntersectionRestriction H D) :
    SaitoRegularCubicHodgeRestriction H := by
  intro q hJ hZ W _ u _ x hx
  let model := D.smooth (U q hJ) (movingCubicRegularOver_smooth q hJ) inferInstance
  exact D.compactLift W model u
    ⟨hx.1, cubicAlgebraicRegularBetti_hodgeClasses_map q hJ H D saito hZ model hx.2⟩

#print axioms saitoRegularCubicHodgeRestriction_of_smoothWeights

/-- An odd compact-support class lifts through the intrinsic intersection
group and hence admits a projective Hodge representative. -/
theorem cubicInteriorOdd_hodgeLift_of_oddIHRestriction (W : Variety)
    (u : U q hJ ⟶ W.toOver) [IsOpenImmersion u.left]
    (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 _)
    (hs : u ≫ d = t q hJ ≫ u)
    (hType : ∀ x, cubicFamilyIH4Sign q x = -x →
      (jIH q hJ).hom x ∈ (W.rationalHodgeClasses 2).map (res u))
    (a : (projectiveOpenInteriorExtension W u 4).hom.range) :
    ∃ b ∈ W.rationalHodgeClasses 2, oddRestrictionQuotient (res d) (res u) b =
      oddRestrictionQuotient (res d) (res u) (rationalOddPart (res d) a.val) := by
  let R := res u
  let S := res d
  let T := res (t q hJ)
  let p := rationalOddPart S
  let I := (jIH q hJ).hom
  let σ := (cubicFamilyIH4Sign q).toLinearMap
  have hComm : R.comp S = T.comp R := by rw [← res_comp,← res_comp,hs]
  have hInter : I.comp σ = T.comp I := by
    ext x
    change jIH q hJ (cubicFamilyIH4Sign q x) = T (jIH q hJ x)
    rw [cubicIH4ToAlgebraicRegularBetti_sign]
    have h := movingCubicRegularAlgebraicSign_points q hJ
    have hf : schemeComplexPointsFunctor.map (t q hJ) =
        (TopCat.isoOfHomeo (movingCubicRegularSignHomeomorph q hJ)).hom := by
      apply TopCat.ext
      exact congrFun h
    change _ = Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map (t q hJ)) 4 (jIH q hJ x)
    rw [hf]
  have hLiftIH : R a.val ∈ I.range := by
    obtain ⟨c,hc⟩ := a.property
    change R a.val ∈ (jIH q hJ).hom.range
    rw [cubicIH4ToAlgebraicRegularBetti_range]
    refine ⟨c,?_⟩
    have e := ConcreteCategory.congr_hom (projectiveOpenInteriorExtension_restrict W u 4) c
    rw [ConcreteCategory.comp_apply,hc] at e
    exact e.symm
  have hRp : R (p a.val) ∈ I.range := by
    obtain ⟨x,hx⟩ := hLiftIH
    refine ⟨rationalOddPart σ x,?_⟩
    have hC := DFunLike.congr_fun hComm a.val
    have hD' := DFunLike.congr_fun hInter x
    change R (S a.val) = T (R a.val) at hC
    change I (σ x) = T (I x) at hD'
    simp only [p,rationalOddPart, LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
      map_smul,map_sub,hC,hD',hx]
  have hOdd : S (p a.val) = -p a.val := by
    have h := DFunLike.congr_fun (res_square d hd) a.val
    change S (S a.val) = a.val at h
    change S ((2 : ℚ)⁻¹ • (a.val - S a.val)) = -((2 : ℚ)⁻¹ • (a.val - S a.val))
    rw [map_smul,map_sub,h,← smul_neg,neg_sub]
  have hRodd : T (R (p a.val)) = -R (p a.val) := by
    have eq := DFunLike.congr_fun hComm (p a.val)
    change R (S (p a.val)) = T (R (p a.val)) at eq
    rw [← eq,hOdd,map_neg]
  obtain ⟨b,hb,hI⟩ := exists_odd_lift_of_mem_range σ T I
    (LinearMap.ext (cubicFamilyIH4Sign_involutive q)) hInter hRp hRodd
  obtain ⟨c,hc,hEq⟩ := hType b hb
  refine ⟨c,hc,Subtype.ext ?_⟩
  have hEq' : R c = R (p a.val) := hEq.trans hI
  have hProjection (x y : W.rationalCohomology 4) (he : R x = R y) : R (p x) = R (p y) := by
    have hl : R (S x) = T (R x) := DFunLike.congr_fun hComm x
    have hr : R (S y) = T (R y) := DFunLike.congr_fun hComm y
    simp only [p,rationalOddPart,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
      map_smul,map_sub,hl,hr,he]
  exact hProjection c (p a.val) hEq'

/-- The Saito restriction comparison provides the projective image of
every diagonal rational class of the intrinsic intersection group. -/
theorem cubicSaitoHodgeClass_mem_compactRestriction
    (W : Variety) (hW : W.complexDimension = 4) (u : U q hJ ⟶ W.toOver) [IsOpenImmersion u.left]
    (H : AbsoluteIntersectionHodgeReadout) (saito : SaitoRegularCubicHodgeRestriction H)
    (hZ : IsIntegral (cubicFamilyAlgebraicOver (coefficients q.rows q.2)).left)
    (a : cubicFamilyIntersectionCohomology q 4) (ha : a ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2) :
    (jIH q hJ).hom a ∈ (W.rationalHodgeClasses 2).map (res u) := by
  apply saito q hJ hZ W hW u
  refine ⟨?_,⟨a,ha,rfl⟩⟩
  apply compactSupportForget_range_le_projectiveRestriction W u 4
  rw [← cubicIH4ToAlgebraicRegularBetti_range q hJ]
  exact LinearMap.mem_range_self (jIH q hJ).hom a

theorem cubicInteriorOdd_hodgeLift (W : Variety) (hW : W.complexDimension = 4) (u : U q hJ ⟶ W.toOver)
    [IsOpenImmersion u.left] (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 _) (hs : u ≫ d = t q hJ ≫ u)
    (H : AbsoluteIntersectionHodgeReadout) (saito : SaitoRegularCubicHodgeRestriction H)
    (hZ : IsIntegral (cubicFamilyAlgebraicOver (coefficients q.rows q.2)).left)
    (hType : ∀ x, cubicFamilyIH4Sign q x = -x → x ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2)
    (a : (projectiveOpenInteriorExtension W u 4).hom.range) :
    ∃ b ∈ W.rationalHodgeClasses 2, oddRestrictionQuotient (res d) (res u) b =
      oddRestrictionQuotient (res d) (res u) (rationalOddPart (res d) a.val) :=
  cubicInteriorOdd_hodgeLift_of_oddIHRestriction q hJ W u d hd hs
    (fun x hx => cubicSaitoHodgeClass_mem_compactRestriction q hJ W hW u H saito hZ x (hType x hx)) a

#print axioms cubicInteriorOdd_hodgeLift_of_oddIHRestriction
#print axioms cubicInteriorOdd_hodgeLift

end
end MumfordUpstream.CubicAmbientTopology
