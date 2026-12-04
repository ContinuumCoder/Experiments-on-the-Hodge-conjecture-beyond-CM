import MumfordUpstream.CurveCorrespondenceCompactification
import MumfordUpstream.CurveDivisorAction
import MumfordUpstream.SupportedHodgeMapExtension
import MumfordUpstream.CurveTransposeSupportedKernel
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.Transport

/-! # Curve kernels for the first cohomology of a supporting threefold -/

namespace Mumford.Betti

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicTopology.Products.CupCohomology
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev cup (V : Variety) (p q : ℕ) :=
  singularCohomologyCup (R := ℚ) (TopCat.of V.analyticSpace) p q

private theorem swap_six_one (V : Variety) (x : V.rationalCohomology 6)
    (y : V.rationalCohomology 1) : cup V 6 1 x y = cup V 1 6 y x := by
  have h := OAI.AlgebraicTopology.Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    (TopCat.of V.analyticSpace) x y
  norm_num [OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.cohomologyCast] at h
  exact h

/-- The proper push of the divisor on `C × W` is the actual
codimension-three correspondence on `C × X` inducing Gysin after
the divisor action on the smooth supporting threefold `W`. -/
theorem exists_curve_correspondence_of_threefold_divisor {C W X : Variety}
    (hC : C.complexDimension = 1) (hW : W.complexDimension = 3) (hX : X.complexDimension = 5)
    (f : W.toOver ⟶ X.toOver) (d : RationalDimensionCycle (nativeProduct C W) 1) :
    ∃ Z : CurveCorrespondence C X, Z.forward =
      (pushforward f 1 5 5 (by simp [hW]) (by simp [hX])).comp
        (curveDivisorAction C W 5 hC (by simp [hW]) d) := by
  let S := nativeProduct C W
  let T := nativeProduct C X
  let p₁ := nativeProductFst C W
  let p₂ := nativeProductSnd C W
  let q₁ := nativeProductFst C X
  let q₂ := nativeProductSnd C X
  let F : S.toOver ⟶ T.toOver := lift p₁ (p₂ ≫ f)
  have hF₁ : F ≫ q₁ = p₁ := lift_fst _ _
  have hF₂ : F ≫ q₂ = p₂ ≫ f := lift_snd _ _
  have hS : S.complexDimension = 4 := (nativeProduct_dim C W).trans (by simp [hC,hW])
  have hT : T.complexDimension = 6 := (nativeProduct_dim C X).trans (by simp [hC,hX])
  have hι := projectiveMap_isProper F
  let z := UnitCap.cyclePushforward F hι 1 3 (by omega) d
  let Z : CurveCorrespondence C X :=
    ⟨hC,hX,T,q₁,q₂,nativeProductLimit C X,hT,z⟩
  refine ⟨Z,?_⟩
  have hclass : T.rationalCycleClass 3 z =
      pushforward F 2 6 6 (by omega) (by omega) (S.rationalCycleClass 1 d) := by
    have hz : z = UnitCap.cyclePushforward F hι 1 3 (by omega) d := rfl
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric, hz,
      DimensionPreserving.Construction.cycleClass_proper_pushforward,
      ← CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact DFunLike.congr_fun (evenPushforward_eq_native F hι 1 3 6 (by omega) (by omega) (by omega))
      (S.rationalCycleClass 1 d)
  apply LinearMap.ext
  intro a
  change pushforward q₂ 7 5 5 (by simp [nativeProduct_dim,hC,hX]) (by simp [hX])
    (cup T 1 6 (pullback q₁ 1 a) (T.rationalCycleClass 3 z)) =
      pushforward f 1 5 5 (by simp [hW]) (by simp [hX])
        (pushforward p₂ 3 1 5 (by simp [nativeProduct_dim,hC,hW]) (by simp [hW])
          (cup S 2 1 (S.rationalCycleClass 1 d) (pullback p₁ 1 a)))
  rw [← swap_six_one, hclass, ← pushforward_cup_pullback F 2 6 1 5
    (by omega) (by omega) (by omega) (by omega), pushforward_comp_eval,
    pushforward_comp_eval, hF₂, pullback_comp_eval, hF₁]

theorem pullback_respects_canonical_weightOne {C W : Variety} (g : C.toOver ⟶ W.toOver)
    (H : WeightOneHodgeStructure (W.rationalCohomology 1))
    (J : WeightOneHodgeStructure (C.rationalCohomology 1))
    (hH : IsCanonicalH1 W H) (hJ : IsCanonicalH1 C J) :
    IsHodgeMap H J (pullback g 1) := by
  intro u hu
  rw [hH.1] at hu
  rw [hJ.1]
  have h := HodgeConjecture.DegreeTwo.Transport.Constructions.complexification_pullback (pointsMap g) 1 u
  change singularCohomologyComplexification (Betti.Scheme.schemePointSpace C.toOver) 1
    ((pullback g 1).baseChange ℂ u) ∈ C.pureBettiSubspace 1 0
  exact h.symm ▸ C.complexBettiPullback_mem_pureBettiSubspace g 1 0 hu

/-- An actual curve detecting the first cohomology of a supporting
threefold yields a curve correspondence with exactly its Gysin image. -/
theorem exists_curve_correspondence_for_threefold_gysin {C W X : Variety}
    [PathConnectedSpace C.analyticSpace] [PathConnectedSpace W.analyticSpace]
    (hC : C.complexDimension = 1) (hW : W.complexDimension = 3) (hX : X.complexDimension = 5)
    (g : C.toOver ⟶ W.toOver) (hg : Function.Injective (pullback g 1))
    (f : W.toOver ⟶ X.toOver)
    (H : WeightOneHodgeStructure (W.rationalCohomology 1))
    (J : WeightOneHodgeStructure (C.rationalCohomology 1))
    (hH : IsCanonicalH1 W H) (hJ : IsCanonicalH1 C J)
    (P : CM.Polarization.WeightOnePolarization J) (hP : P.form = pairingLinear C 1 1 (by simp [hC])) :
    ∃ Z : CurveCorrespondence C X,
      Z.forward.range = (pushforward f 1 5 5 (by simp [hW]) (by simp [hX])).range := by
  obtain ⟨u,hu,hu'⟩ := exists_hodgeMap_extension_of_injective H J H P (pullback g 1) hg
    (pullback_respects_canonical_weightOne g H J hH hJ) LinearMap.id (isHodgeMap_id H)
  obtain ⟨d,hd⟩ := exists_curveDivisorAction_of_weightOne_map C W hC 5 (by simp [hW])
    J H hJ hH P hP u hu
  obtain ⟨Z,hZ⟩ := exists_curve_correspondence_of_threefold_divisor hC hW hX f d
  refine ⟨Z,?_⟩
  rw [hZ,hd]
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    exact ⟨u c,rfl⟩
  · rintro _ ⟨w,rfl⟩
    have hw := DFunLike.congr_fun hu' w
    exact ⟨pullback g 1 w, congrArg (pushforward f 1 5 5 (by simp [hW]) (by simp [hX])) hw⟩

/-- A finite set of resolved threefold supports gives the detecting
curve transposes as soon as the middle pairing is nondegenerate on
the given pulled-back subspace. -/
theorem exists_detecting_curve_transposes_of_threefold_gysin
    {I : Type} [Fintype I] {C W : I → Variety} {X : Variety}
    [∀ i, PathConnectedSpace (C i).analyticSpace] [∀ i, PathConnectedSpace (W i).analyticSpace]
    {U : Type*} [AddCommGroup U] [Module ℚ U]
    (hC : ∀ i, (C i).complexDimension = 1) (hW : ∀ i, (W i).complexDimension = 3)
    (hX : X.complexDimension = 5) (g : ∀ i, (C i).toOver ⟶ (W i).toOver)
    (hg : ∀ i, Function.Injective (pullback (g i) 1)) (f : ∀ i, (W i).toOver ⟶ X.toOver)
    (H : ∀ i, WeightOneHodgeStructure ((W i).rationalCohomology 1))
    (J : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hH : ∀ i, IsCanonicalH1 (W i) (H i)) (hJ : ∀ i, IsCanonicalH1 (C i) (J i))
    (P : ∀ i, CM.Polarization.WeightOnePolarization (J i))
    (hP : ∀ i, (P i).form = pairingLinear (C i) 1 1 (by simp [hC i]))
    (r : U →ₗ[ℚ] X.rationalCohomology 5)
    (hgen : ∀ u, ∃ w : ∀ i, (W i).rationalCohomology 1,
      r u = ∑ i, pushforward (f i) 1 5 5 (by simp [hW i]) (by simp [hX]) (w i))
    (hND : ∀ u : U, (∀ v : U, pairing X 5 5 (by simp [hX]) (r v) (r u) = 0) → u = 0) :
    ∃ Z : ∀ i, CurveCorrespondence (C i) X, Function.Injective ((sumTranspose Z).comp r) := by
  classical
  choose Z hZ using fun i => exists_curve_correspondence_for_threefold_gysin
    (hC i) (hW i) hX (g i) (hg i) (f i) (H i) (J i) (hH i) (hJ i) (P i) (hP i)
  refine ⟨Z,sumTranspose_injective_on_generated_subspace Z hX r ?_ hND⟩
  intro u
  obtain ⟨w,hw⟩ := hgen u
  have hRange (i : I) : pushforward (f i) 1 5 5 (by simp [hW i]) (by simp [hX]) (w i)
      ∈ (Z i).forward.range := by
    rw [hZ]
    exact ⟨w i,rfl⟩
  choose c hc using hRange
  refine ⟨c,?_⟩
  simpa only [sumForward, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,hc] using hw.symm

#print axioms exists_curve_correspondence_of_threefold_divisor
#print axioms exists_curve_correspondence_for_threefold_gysin
#print axioms exists_detecting_curve_transposes_of_threefold_gysin

end

end Mumford.Betti
