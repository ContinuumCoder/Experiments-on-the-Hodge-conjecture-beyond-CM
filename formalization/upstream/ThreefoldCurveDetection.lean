import MumfordUpstream.ThreefoldCurveGeneration
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong
import OAI.AlgebraicGeometry.Cycles.Functoriality.Resolution
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Curves detecting first cohomology on a smooth projective threefold -/

namespace Mumford.Betti

open CategoryTheory AlgebraicGeometry OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.HodgeConjecture
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution.CM.Abelian
open HodgeComparison.Powers.CM.Construction HodgeComparison.TopCup.CM.Construction
open HodgeComparison.KahlerTopTrace.CM.Construction HodgeComparison.CupScalarExtension.CM.Construction
open HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private abbrev cup (V : Variety) (p q : ℕ) :=
  singularCohomologyCup (R := ℚ) (TopCat.of V.analyticSpace) p q

private abbrev coefficients (V : Variety) (n : ℕ) :=
  singularCohomologyComplexification (Betti.Scheme.schemePointSpace V.toOver) n

private theorem fubiniStudySquare_algebraic (W : Variety) :
    fubiniStudyPowerQ W 2 ∈ W.geometricAlgebraicClasses 2 := by
  have hH : W.IsRationalHodgeClass 1 (fubiniStudyClassQ W) := by
    change W.rationalCohomologyInclusion 2 (fubiniStudyClassQ W) ∈ W.pureBettiSubspace 1 1
    exact (W.mem_pureBettiSubspace_iff 1 1 _).mpr ⟨fubiniStudyClosedForm W,
      (OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasManifoldBidegree_iff_tangentBidegree _).mp
        (HodgeComparison.IntrinsicProjectiveCharts.CM.Construction.varietyFubiniStudyForm_hasBidegree W),
      fubiniStudyClassQ_comparison W⟩
  have hAlg : fubiniStudyClassQ W ∈ W.geometricAlgebraicClasses 1 :=
    DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional W _ hH
  have h₁ : fubiniStudyPowerQ W 1 = fubiniStudyClassQ W := by
    change cup W 0 2 (singularCohomologyCupUnit (R := ℚ) (TopCat.of W.analyticSpace)) _ = _
    exact cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj (TopCat.of W.analyticSpace))
      (fubiniStudyClassQ W)
  have h₂ : fubiniStudyPowerQ W 2 = evenCup W 1 1 (fubiniStudyClassQ W) (fubiniStudyClassQ W) := by
    change cup W 2 2 (fubiniStudyPowerQ W 1) (fubiniStudyClassQ W) = _
    rw [h₁]
    rfl
  rw [h₂]
  exact evenCup_preserves_algebraic W 1 1 _ _ hAlg hAlg

private theorem topCup_detects_threefold_h1 (W : Variety) (hW : W.complexDimension = 3)
    (x : W.rationalCohomology 1)
    (h : ∀ y, rationalH1TopCup W 2 y x = 0) : x = 0 := by
  let H := canonicalH1 W
  let t : Complexification (W.rationalCohomology 1) := (1 : ℂ) ⊗ₜ[ℚ] x
  let F := LinearMap.BilinMap.baseChange ℂ (rationalH1TopCup W 2)
  have hzero (y : Complexification (W.rationalCohomology 1)) : F y t = 0 := by
    induction y using TensorProduct.inductionOn with
    | tmul c y => simp [F,t,LinearMap.BilinMap.baseChange_tmul,h y]
    | add y z hy hz => rw [map_add,LinearMap.add_apply,hy,hz,add_zero]
  have hdim : 2 + 1 = Module.finrank ℂ W.analyticModel := by
    rw [W.analyticModel_complex_finrank,hW]
  have ht : t ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp ht
  let c := coefficientConjugation (W.rationalCohomology 1)
  have hct : c t = t := by simp [c,t]
  have hcv : c v ∈ H.holomorphic := (H.conjugate_mem _).mp (by simpa [c] using hv)
  have hcu : c u ∈ H.antiholomorphic := (H.conjugate_mem _).mpr hu
  have hsub : u - c v = c u - v := by
    have e := congrArg c he
    rw [map_add,hct] at e
    calc
      u - c v = (u + v) - (v + c v) := by abel
      _ = (c u + c v) - (v + c v) := by rw [he,e]
      _ = c u - v := by abel
  have hn : c u = v := sub_eq_zero.mp (hsub ▸
    (Submodule.disjoint_def.mp H.complementary.disjoint) (u - c v)
      (H.holomorphic.sub_mem hu hcv) (hsub.symm ▸ H.antiholomorphic.sub_mem hcu hv))
  have hIso : F u u = 0 := by
    apply (bettiComplexificationEquiv W 6).injective
    change coefficients W 6 (F u u) = coefficients W 6 0
    exact (rationalH1TopCup_scalarExtension W 2 u u).trans
      ((complexH1TopCup_holomorphic_zero W 2 hdim _ _ hu hu).trans (map_zero _).symm)
  have hz := hzero u
  rw [← he,map_add,hIso,zero_add,← hn] at hz
  have hu0 : u = 0 := by
    by_contra hne
    have hcne : coefficients W 1 u ≠ 0 := fun hz => hne ((bettiComplexificationEquiv W 1).injective
      (hz.trans (map_zero _).symm))
    have hp := fubiniStudyTopTrace_holomorphic_positive W 2 hdim (coefficients W 1 u) hu hcne
    have hT : complexH1TopCup W 2 (coefficients W 1 u)
        (coefficients W 1 (coefficientConjugation (W.rationalCohomology 1) u)) = 0 :=
      (rationalH1TopCup_scalarExtension W 2 u (c u)).symm.trans
        ((congrArg (coefficients W 6) hz).trans (map_zero _))
    rw [complexification_conjugation] at hT
    rw [hT,map_zero,mul_zero,Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have hz : t = 0 := by
    rw [← he,← hn,hu0,map_zero,add_zero]
  have hcoeff : coefficients W 1 t = W.rationalCohomologyInclusion 1 x := by
    change singularCohomologyComplexification (Betti.Scheme.schemePointSpace W.toOver) 1
      ((1 : ℂ) ⊗ₜ[ℚ] x) = _
    rw [singularCohomologyComplexification_tmul, one_smul]
    rfl
  apply W.rationalCohomologyInclusion_injective 1
  rw [← hcoeff, hz, map_zero]
  exact (W.rationalCohomologyInclusion 1).hom.map_zero.symm

/-- Resolve the components of an algebraic representative of the
square of the ample class. The resulting finite family of actual curves
detects the rational first cohomology of the threefold. -/
theorem exists_detecting_curve_family_of_threefold (W : Variety) (hW : W.complexDimension = 3) :
    ∃ (z : RationalDimensionCycle W 2) (C : z.support → Variety)
      (g : ∀ i, (C i).toOver ⟶ W.toOver),
      (∀ i, (C i).complexDimension = 1) ∧
      ∀ x : W.rationalCohomology 1, (∀ i, pullback (g i) 1 x = 0) → x = 0 := by
  classical
  obtain ⟨z,hz⟩ := fubiniStudySquare_algebraic W
  have hc : W.rationalCycleClass 2 z = fubiniStudyPowerQ W 2 := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact hz
  choose C g hg hres hdeg using fun i : z.support => cycleSupport_has_resolution
    Resolution.Blowups.Strong.Construction.resolution_of_singularities i.val
  have hC (i : z.support) : (C i).complexDimension = 1 := by have h := hdeg i; omega
  refine ⟨z,C,g,hC,?_⟩
  intro x hx
  have hCl (i : z.support) : i.val.rationalCycleClass =
      pushforward (g i) 0 4 2 (by simp [hC i]) (by simp [hW]) (UnitCap.cohomologyUnit (C i)) := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClass_eq_geometric]
    exact (Cycles.Functoriality.Resolution.Construction.cycleClass_of_resolution i.val (g i) (hg i)
      (hres i) (hdeg i)).trans (DFunLike.congr_fun
        (evenPushforward_eq_native (g i) (hg i) 0 2 2 (hdeg i) (by simp [hC i]) (by simp [hW])) _)
  have hp (i : z.support) : cup W 4 1 i.val.rationalCycleClass x = 0 := by
    rw [hCl]
    rw [← pushforward_cup_pullback (g i) 0 4 1 1 (by simp [hC i]) (by simp [hW])
      (by simp [hC i]) (by simp [hW]),hx i,map_zero,map_zero]
  have hed : cup W 4 1 (fubiniStudyPowerQ W 2) x = 0 := by
    rw [← hc,W.rationalCycleClass_apply,Finsupp.sum]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
    exact Finset.sum_eq_zero fun j hj => by rw [hp ⟨j,hj⟩,smul_zero]
  apply topCup_detects_threefold_h1 W hW x
  intro y
  change cup W 2 4 (cup W 1 1 y x) (fubiniStudyPowerQ W 2) = 0
  have hAssoc : cup W 2 4 (cup W 1 1 y x) (fubiniStudyPowerQ W 2) =
      cup W 1 5 y (cup W 1 4 x (fubiniStudyPowerQ W 2)) :=
    cohomologyCup_assoc (TopCat.toSSet.obj (TopCat.of W.analyticSpace)) y x (fubiniStudyPowerQ W 2)
  have hs : cup W 1 4 x (fubiniStudyPowerQ W 2) = cup W 4 1 (fubiniStudyPowerQ W 2) x := by
    have hs := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm (TopCat.of W.analyticSpace)
      x (fubiniStudyPowerQ W 2)
    norm_num [cohomologyCast] at hs
    exact hs
  rw [hAssoc,hs,hed,map_zero]

#print axioms exists_detecting_curve_family_of_threefold

end

end Mumford.Betti
