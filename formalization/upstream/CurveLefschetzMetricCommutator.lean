import MumfordUpstream.CurveLefschetzExteriorSymbols
import OAI.Analysis.HodgeTheory.Decomposition.LefschetzSymbol
import OAI.Analysis.HodgeTheory.Decomposition.BilinearPairAlgebra

/-! The Lefschetz commutator on a real eight-dimensional Hermitian
tangent space, using the alternating covectors of the de Rham model. -/

namespace Mumford.Betti

open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.BilinearFormMetric.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.BilinearPairAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.BilinearSymbolAdjoint.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.BivectorContraction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ContractionAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ExteriorPair.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Form.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.KoszulConnection.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.LefschetzSymbol.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MetricDualBasis.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1700000

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [Fintype ι]

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

private theorem J_twice (x : E) : J E (J E x) = -x := by
  change Complex.I • (Complex.I • x) = -x
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

variable (b : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
  (hpos : ∀ u : E, u ≠ 0 → 0 < g u u) (hg : ∀ u v, g u v = g v u)
  (hJ : ∀ u v, g (J E u) v = -g u (J E v)) (kform : FormValue E 2)
  (hReal : ∀ v, (kform v).im = 0)
  (hk : ∀ u v, realTwoFormContraction kform u v = g (J E u) v)

private abbrev ξ (i : ι) := (b.coord i).toContinuousLinearMap
private abbrev η (i : ι) := realTwoFormContraction kform (b i)
private abbrev s (i : ι) := bilinearMetricSharp g (ξ b i)
private abbrev H (i : ι) := J E (s b g i)

include hpos hk in
private theorem kahlerGenerator_sharp (i : ι) : bilinearMetricSharp g (η b kform i) = J E (b i) := by
  apply positive_bilinear_left_ext g hpos
  intro v
  rw [bilinearMetricSharp_pair g hpos]
  exact hk _ _

include hpos hg hJ hk in
private theorem kahlerDualExpansion (v : E) : ∑ i, η b kform i v • H b g i = v := by
  have hs : bilinearMetricSharp g (g (J E v)) = J E v := by
    apply positive_bilinear_left_ext g hpos
    exact bilinearMetricSharp_pair g hpos (g (J E v))
  have he (i : ι) : η b kform i v = -(g (J E v) (b i)) := by rw [hk, hJ, hg]
  calc
    _ = J E (-(∑ i, g (J E v) (b i) • s b g i)) := by
      simp only [he, neg_smul, Finset.sum_neg_distrib, map_neg, map_sum, map_smul]
    _ = J E (-(J E v)) := by rw [bilinearMetricSharp_dual_expansion g b, hs]
    _ = v := by rw [map_neg, J_twice, neg_neg]

include hpos hg hJ hk in
private theorem lefSymbol_pair_commutator [LinearOrder ι] (n : ℕ) (i : ι) (a : FormValue E (n+2)) :
    metricLefschetzContraction (n+2) g b
        (exteriorDifferentialSymbol (n+3) (ξ b i) (exteriorDifferentialSymbol (n+2) (η b kform i) a)) =
      exteriorDifferentialSymbol (n+1) (ξ b i)
        (exteriorDifferentialSymbol n (η b kform i) (metricLefschetzContraction n g b a)) + a -
      exteriorDifferentialSymbol (n+1) (ξ b i) (exteriorContraction (n+1) (b i) a) -
      exteriorDifferentialSymbol (n+1) (η b kform i) (exteriorContraction (n+1) (H b g i) a) := by
  have hOuter := eq_add_of_sub_eq (metricLefschetzContraction_symbol (n+1) g hpos hg hJ b
    (ξ b i) (exteriorDifferentialSymbol (n+2) (η b kform i) a))
  have hInner := eq_add_of_sub_eq (metricLefschetzContraction_symbol n g hpos hg hJ b (η b kform i) a)
  have hEntry : η b kform i (H b g i) = 1 := by
    rw [hk, hJ, J_twice, map_neg, neg_neg, hg, bilinearMetricSharp_pair g hpos]
    change b.repr (b i) i = 1
    rw [b.repr_self, Finsupp.single_eq_same]
  have hContraction := eq_sub_of_add_eq (exteriorSymbol_contraction (n+1) (η b kform i) (H b g i) a)
  rw [hEntry, one_smul] at hContraction
  have hJb : Complex.I • J E (b i) = -(b i) := J_twice (b i)
  rw [kahlerGenerator_sharp b g hpos kform hk, hJb] at hInner
  rw [show exteriorContraction (n+1) (-(b i)) a = -exteriorContraction (n+1) (b i) a from
      a.curryLeft.map_neg (b i)] at hInner
  change metricLefschetzContraction (n+2) g b
      (exteriorDifferentialSymbol (n+3) (ξ b i) (exteriorDifferentialSymbol (n+2) (η b kform i) a)) =
    exteriorContraction (n+2) (H b g i) (exteriorDifferentialSymbol (n+2) (η b kform i) a) +
      exteriorDifferentialSymbol (n+1) (ξ b i) (metricLefschetzContraction (n+1) g b
        (exteriorDifferentialSymbol (n+2) (η b kform i) a)) at hOuter
  rw [hOuter, hInner, hContraction, map_add, map_neg]
  abel

include hpos hg hJ hReal hk in
theorem kahlerWedge_commutator_degreeThree [LinearOrder ι] (hcard : Fintype.card ι = 8) (a : FormValue E 3) :
    metricLefschetzContraction 3 g b (covectorWedge (p := 2) (q := 3) kform a) =
      covectorWedge (p := 2) (q := 1) kform (metricLefschetzContraction 1 g b a) + a := by
  have hJsum := sum_exteriorSymbol_contraction_of_dual_expansion (η b kform) (H b g)
    (kahlerDualExpansion b g hpos hg hJ kform hk) 2 a
  have hBsum := sum_exteriorSymbol_contraction_of_dual_expansion (ξ b) b
    (fun v => b.sum_repr v) 2 a
  rw [wedge_realTwoForm_three_eq_doubleSymbol b kform a hReal,
    wedge_realTwoForm_one_eq_doubleSymbol b kform _ hReal, map_smul, map_sum]
  simp only [lefSymbol_pair_commutator b g hpos hg hJ kform hk 1, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, hJsum, hBsum]
  have h8 : (8 : ℕ) • a = (8 : ℝ) • a := (Nat.cast_smul_eq_nsmul ℝ 8 a).symm
  rw [h8]
  norm_num
  module

/-- Exterior multiplication by a real two-form, written through
the two one-form exterior symbols. -/
def metricLefschetzWedge (n : ℕ) : FormValue E n →L[ℝ] FormValue E (n+2) :=
  (1 / 2 : ℝ) • ∑ i, (exteriorSymbolBilinear (n+1) (ξ b i)).comp
    (exteriorSymbolBilinear n (η b kform i))

theorem metricLefschetzWedge_apply (n : ℕ) (a : FormValue E n) :
    metricLefschetzWedge b kform n a = (1 / 2 : ℝ) • ∑ i,
      exteriorDifferentialSymbol (n+1) (ξ b i) (exteriorDifferentialSymbol n (η b kform i) a) := by
  simp only [metricLefschetzWedge, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, exteriorSymbolBilinear_apply]

include hpos hg hJ hk in
theorem metricLefschetzWedge_commutator [LinearOrder ι] (n : ℕ) (a : FormValue E (n+2)) :
    metricLefschetzContraction (n+2) g b (metricLefschetzWedge b kform (n+2) a) =
      metricLefschetzWedge b kform n (metricLefschetzContraction n g b a) +
        ((Fintype.card ι : ℝ)/2 - (n+2 : ℕ)) • a := by
  have hJsum := sum_exteriorSymbol_contraction_of_dual_expansion (η b kform) (H b g)
    (kahlerDualExpansion b g hpos hg hJ kform hk) (n+1) a
  have hBsum := sum_exteriorSymbol_contraction_of_dual_expansion (ξ b) b
    (fun v => b.sum_repr v) (n+1) a
  rw [metricLefschetzWedge_apply, metricLefschetzWedge_apply, map_smul, map_sum]
  simp only [lefSymbol_pair_commutator b g hpos hg hJ kform hk n, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hJsum, hBsum]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  module

include hpos hg in
private theorem formPair_real_smul_left [LinearOrder ι] (n : ℕ) (t : ℝ) (a c : FormValue E n) :
    bilinearFormMetricPair b n g (t • a) c = t • bilinearFormMetricPair b n g a c := by
  calc
    _ = star (bilinearFormMetricPair b n g c (t • a)) :=
      (bilinearFormMetricPair_symm b n g hg hpos (t • a) c).symm
    _ = t • star (bilinearFormMetricPair b n g c a) := by
      rw [bilinearFormMetricPair_real_smul_right, star_smul, star_trivial]
    _ = _ := congrArg (t • ·) (bilinearFormMetricPair_symm b n g hg hpos a c)

include hpos hg hReal hk in
private theorem kahlerWedge_one_pair [LinearOrder ι] (a : FormValue E 1) (c : FormValue E 3) :
    bilinearFormMetricPair b 3 g (covectorWedge (p := 2) (q := 1) kform a) c =
      bilinearFormMetricPair b 1 g a (metricLefschetzContraction 1 g b c) := by
  rw [wedge_realTwoForm_one_eq_doubleSymbol b kform a hReal, formPair_real_smul_left b g hpos hg,
    bilinearFormMetricPair_sum_left]
  simp only [bilinearFormMetricPair_exteriorSymbol b _ g hg hpos, kahlerGenerator_sharp b g hpos kform hk]
  rw [metricLefschetzContraction, ContinuousLinearMap.smul_apply, bivectorContraction_apply,
    bilinearFormMetricPair_real_smul_right, bilinearFormMetricPair_sum_right]
  rfl

include hpos hg hk in
theorem metricLefschetzWedge_pair [LinearOrder ι] (n : ℕ) (a : FormValue E n)
    (c : FormValue E (n+2)) :
    bilinearFormMetricPair b (n+2) g (metricLefschetzWedge b kform n a) c =
      bilinearFormMetricPair b n g a (metricLefschetzContraction n g b c) := by
  rw [metricLefschetzWedge_apply, formPair_real_smul_left b g hpos hg, bilinearFormMetricPair_sum_left]
  simp only [bilinearFormMetricPair_exteriorSymbol b _ g hg hpos, kahlerGenerator_sharp b g hpos kform hk]
  rw [metricLefschetzContraction, ContinuousLinearMap.smul_apply, bivectorContraction_apply,
    bilinearFormMetricPair_real_smul_right, bilinearFormMetricPair_sum_right]
  rfl

include hpos hg in
private theorem formPair_self_re_nonneg [LinearOrder ι] (n : ℕ) (a : FormValue E n) :
    0 ≤ (bilinearFormMetricPair b n g a a).re := by
  rw [bilinearFormMetricPair_eq_intrinsic b n g hg hpos]
  exact formMetricPair_nonneg n _

include hpos hg in
private theorem formPair_self_re_definite [LinearOrder ι] (n : ℕ) (a : FormValue E n)
    (ha : (bilinearFormMetricPair b n g a a).re = 0) : a = 0 := by
  rw [bilinearFormMetricPair_eq_intrinsic b n g hg hpos] at ha
  have hz := formMetricPair_definite n (positiveMetricCoordinateForm g hg hpos n a) (by
    rw [← formMetricPair_self_re, ha]
    rfl)
  let e := realMetricFiberContinuousEquiv (positiveBilinearCore g hg hpos)
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun f => f (fun i => e.symm (v i))) hz
  change a (fun i => e (e.symm (v i))) = 0 at hv
  change a v = 0
  simpa only [e.apply_symm_apply] using hv

include hpos hg hJ hk in
private theorem lefschetz_contraction_wedge_degreeTwo_eq_zero [LinearOrder ι]
    (hcard : Fintype.card ι = 8) (a : FormValue E 2)
    (ha : metricLefschetzContraction 2 g b (metricLefschetzWedge b kform 2 a) = 0) : a = 0 := by
  let c := metricLefschetzContraction 0 g b a
  have h := metricLefschetzWedge_commutator b g hpos hg hJ kform hk 0 a
  rw [ha, hcard] at h
  norm_num at h
  have hp := congrArg (fun x => bilinearFormMetricPair b 2 g x a) h
  change bilinearFormMetricPair b 2 g 0 a =
    bilinearFormMetricPair b 2 g (metricLefschetzWedge b kform 0 c + (2 : ℝ) • a) a at hp
  rw [show bilinearFormMetricPair b 2 g 0 a = 0 from (by
    rw [OAI.Analysis.HodgeTheory.Decomposition.BilinearMetricInner.Constructions.bilinearFormMetricPair_eq_inner,
      map_zero, map_zero, inner_zero_left]), bilinearFormMetricPair_add_left,
    metricLefschetzWedge_pair b g hpos hg kform hk 0 c a, formPair_real_smul_left b g hpos hg] at hp
  have hr := congrArg Complex.re hp
  rw [Complex.zero_re, Complex.add_re] at hr
  have hn := formPair_self_re_nonneg b g hpos hg 0 c
  have ha' := formPair_self_re_nonneg b g hpos hg 2 a
  have he : ((2 : ℝ) • bilinearFormMetricPair b 2 g a a).re =
      2 * (bilinearFormMetricPair b 2 g a a).re := by simp
  rw [he] at hr
  exact formPair_self_re_definite b g hpos hg 2 a (by linarith)

include hpos hg hJ hk in
theorem metricLefschetzWedge_square_degreeTwo_injective [LinearOrder ι] (hcard : Fintype.card ι = 8) :
    Function.Injective ((metricLefschetzWedge b kform 4).comp (metricLefschetzWedge b kform 2)) := by
  change Function.Injective (((metricLefschetzWedge b kform 4).comp (metricLefschetzWedge b kform 2)).toLinearMap)
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro a ha
  change metricLefschetzWedge b kform 4 (metricLefschetzWedge b kform 2 a) = 0 at ha
  have h := metricLefschetzWedge_commutator b g hpos hg hJ kform hk 2 (metricLefschetzWedge b kform 2 a)
  rw [ha,map_zero,hcard] at h
  norm_num at h
  let v := metricLefschetzContraction 2 g b (metricLefschetzWedge b kform 2 a)
  have hv : metricLefschetzWedge b kform 2 v = 0 := by
    change 0 = metricLefschetzWedge b kform 2 v + (0 : ℝ) • metricLefschetzWedge b kform 2 a at h
    have hz : (0 : ℝ) • metricLefschetzWedge b kform 2 a = (0 : FormValue E 4) := by
      ext w
      change (0 : ℝ) • metricLefschetzWedge b kform 2 a w = 0
      exact zero_smul ℝ _
    rw [hz, add_zero] at h
    exact h.symm
  have hΛv : metricLefschetzContraction 2 g b (metricLefschetzWedge b kform 2 v) = 0 := by rw [hv,map_zero]
  have hzero : v = 0 := lefschetz_contraction_wedge_degreeTwo_eq_zero b g hpos hg hJ kform hk hcard v hΛv
  rw [Submodule.mem_bot]
  exact lefschetz_contraction_wedge_degreeTwo_eq_zero b g hpos hg hJ kform hk hcard a hzero

include b hpos hg hJ hReal hk in
theorem kahlerWedge_degreeThree_zero_imp_zero [LinearOrder ι] (hcard : Fintype.card ι = 8)
    (a : FormValue E 3) (ha : covectorWedge (p := 2) (q := 3) kform a = 0) : a = 0 := by
  let c := metricLefschetzContraction 1 g b a
  have h := kahlerWedge_commutator_degreeThree b g hpos hg hJ kform hReal hk hcard a
  rw [ha, map_zero] at h
  have hp := congrArg (fun x => bilinearFormMetricPair b 3 g x a) h
  change bilinearFormMetricPair b 3 g 0 a = bilinearFormMetricPair b 3 g (covectorWedge (p := 2) (q := 1) kform c + a) a at hp
  rw [show bilinearFormMetricPair b 3 g 0 a = 0 from (by
      rw [OAI.Analysis.HodgeTheory.Decomposition.BilinearMetricInner.Constructions.bilinearFormMetricPair_eq_inner,
        map_zero, map_zero, inner_zero_left]), bilinearFormMetricPair_add_left,
    kahlerWedge_one_pair b g hpos hg kform hReal hk] at hp
  have hr := congrArg Complex.re hp
  rw [Complex.zero_re, Complex.add_re] at hr
  have hn := formPair_self_re_nonneg b g hpos hg 1 c
  have hna := formPair_self_re_nonneg b g hpos hg 3 a
  exact formPair_self_re_definite b g hpos hg 3 a (by linarith)

#print axioms kahlerWedge_commutator_degreeThree
#print axioms kahlerWedge_degreeThree_zero_imp_zero
#print axioms metricLefschetzWedge_commutator
#print axioms metricLefschetzWedge_pair
#print axioms metricLefschetzWedge_square_degreeTwo_injective

end
end Mumford.Betti
