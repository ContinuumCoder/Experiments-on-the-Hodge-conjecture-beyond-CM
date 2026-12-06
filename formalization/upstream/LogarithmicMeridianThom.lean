import MumfordUpstream.LogarithmicMeridianBetti
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.WindingResidue

/-! The logarithmic differential and the ordinary rational winding class
in the same punctured normal line. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory Opposite Set Topology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open scoped Simplicial
open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev degree := (2 * (Real.pi : ℂ) * Complex.I : ℂ)
private abbrev Λ : Submodule ℤ ℂ := (AddSubgroup.zmultiples degree).toIntSubmodule
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev P := ExponentialCocycleQ.Constructions.ExponentialCocycle.Punctured
private abbrev K := TopCat.toSSet.obj P
private abbrev T := SingularPeriodsD.Constructions.SingularPeriods.Base Λ
private abbrev proj := SingularPeriodsD.Constructions.SingularPeriods.projection Λ
private abbrev expMap := ExponentialCocycleQ.Constructions.ExponentialCocycle.exponentialMap
private abbrev edge := PeriodEdges.Constructions.SingularPeriods.vectorEdge degree
private abbrev loop := WindingNormalization.Constructions.ExponentialCocycle.standardLoop

private theorem exp_eq_iff (z w : ℂ) :
    expMap z = expMap w ↔ (z : T) = (w : T) := by
  change (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : P) = ⟨Complex.exp w, Complex.exp_ne_zero w⟩ ↔ _
  rw [Subtype.ext_iff,Complex.exp_eq_exp_iff_exists_int,QuotientAddGroup.eq_iff_sub_mem]
  change (∃ n : ℤ, z = w + n * degree) ↔ z-w ∈ AddSubgroup.zmultiples degree
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,by rw [zsmul_eq_mul,h]; ring⟩
  · rintro ⟨n,h⟩
    exact ⟨n,by rw [zsmul_eq_mul] at h; linear_combination -h⟩

private def expQuotientMap : T → P :=
  Quotient.lift expMap (fun z w h => (exp_eq_iff z w).mpr (Quotient.sound h))

private def expQuotientEquiv : T ≃ P :=
  Equiv.ofBijective expQuotientMap ⟨by
    intro a b h
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact (exp_eq_iff _ _).mp h,
    by
    intro z
    obtain ⟨w,hw⟩ := ExponentialCocycleQ.Constructions.ExponentialCocycle.exponentialMap_surjective z
    exact ⟨(w : T),hw⟩⟩

private def expQuotientHomeomorph : T ≃ₜ P :=
  expQuotientEquiv.toHomeomorph (fun U => by
    have hq := (isQuotientMap_quotient_mk'
      (s := QuotientAddGroup.leftRel Λ.toAddSubgroup)).isCoinducing
    have he := Complex.isAddQuotientCoveringMap_exp.isOpenQuotientMap.isQuotientMap.isCoinducing
    rw [← hq.isOpen_preimage, ← he.isOpen_preimage]
    rfl)

private def expQuotientIso : T ≅ P := TopCat.isoOfHomeo expQuotientHomeomorph

private theorem proj_expQuotientIso : proj ≫ expQuotientIso.hom = expMap := by
  apply TopCat.ext
  intro z
  rfl

private def periodGenerator : Λ := ⟨degree, AddSubgroup.mem_zmultiples _⟩

private theorem periodGenerator_spans (a : Λ) : ∃ n : ℤ, a = n • periodGenerator := by
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp a.property
  exact ⟨n,Subtype.ext hn.symm⟩

/-- On the ordinary punctured complex plane, the positive exponential
meridian detects degree-one singular cohomology with field coefficients. -/
theorem puncturedPlane_oneClasses_eq_of_meridian {F : Type} [Field F]
    (a b : Representatives.singularCocycles (ModuleCat.of F F) P 1)
    (h : Coefficients.simplicialEvaluation K (ModuleCat.of F F) loop a.val =
      Coefficients.simplicialEvaluation K (ModuleCat.of F F) loop b.val) :
    Representatives.singularClass (ModuleCat.of F F) P 1 a =
      Representatives.singularClass (ModuleCat.of F F) P 1 b := by
  let A := ModuleCat.of F F
  let : DiscreteTopology Λ := NormedSpace.discreteTopology_zmultiples degree
  let f := Functor.singularPullback A expQuotientIso.hom
  let a' := RepresentativesNaturality.cochainCocycleMap f 1 a
  let b' := RepresentativesNaturality.cochainCocycleMap f 1 b
  suffices heq : Representatives.singularClass A T 1 a' = Representatives.singularClass A T 1 b' by
    let e := (Functor.singularCohomologyFunctor A 1).mapIso expQuotientIso.op
    apply e.toLinearEquiv.injective
    change HomologicalComplex.homologyMap f 1 (Representatives.singularClass A P 1 a) =
      HomologicalComplex.homologyMap f 1 (Representatives.singularClass A P 1 b)
    exact (RepresentativesNaturality.cochainClass_naturality f 1 a).trans
      (heq.trans (RepresentativesNaturality.cochainClass_naturality f 1 b).symm)
  apply SingularPeriodsD.Constructions.SingularPeriods.cohomologyPeriod_injective Λ
  rw [SingularPeriodsD.Constructions.SingularPeriods.cohomologyPeriod_class,
      SingularPeriodsD.Constructions.SingularPeriods.cohomologyPeriod_class]
  have hPeriod (c : Representatives.singularCocycles A P 1) :
      SingularPeriodsD.Constructions.SingularPeriods.periodHom Λ
        (RepresentativesNaturality.cochainCocycleMap f 1 c) periodGenerator =
          Coefficients.simplicialEvaluation K A loop c.val := by
    rw [PeriodEdges.Constructions.SingularPeriods.periodHom_eq_edge_evaluation Λ _ _ edge
      (PeriodEdges.Constructions.SingularPeriods.vectorEdge_zero _)
      (PeriodEdges.Constructions.SingularPeriods.vectorEdge_one _)]
    change Coefficients.simplicialEvaluation (TopCat.toSSet.obj T) A
      ((TopCat.toSSet.map proj).app (op ⦋1⦌) edge)
        ((Functor.simplicialPullback A (TopCat.toSSet.map expQuotientIso.hom)).f 1 c.val) = _
    rw [Formulas.evaluation_pullback_apply]
    have hface := ConcreteCategory.congr_hom (NatTrans.congr_app
      (TopCat.toSSet.map_comp proj expQuotientIso.hom) (op ⦋1⦌)) edge
    rw [proj_expQuotientIso] at hface
    change loop = ((TopCat.toSSet.map expQuotientIso.hom).app (op ⦋1⦌))
      (((TopCat.toSSet.map proj).app (op ⦋1⦌)) edge) at hface
    rw [← hface]
  ext x
  obtain ⟨n,rfl⟩ := periodGenerator_spans x
  rw [map_zsmul, map_zsmul, hPeriod a, hPeriod b, h]

private theorem smoothMeridian_one_eq : (smoothMeridian 1 (by norm_num)).val = loop := by
  let e := P.toSSetObjEquiv (op ⦋1⦌)
  apply e.injective
  apply ContinuousMap.ext
  intro w
  apply Subtype.ext
  have h := smoothMeridian_apply 1 (by norm_num) w
  change ((e (smoothMeridian 1 (by norm_num)).val) w).val =
    (1:ℝ) • Complex.exp ((w.weights : Fin 2 → ℝ) 1 • degree) at h
  rw [h,one_smul]
  change Complex.exp ((w.weights : Fin 2 → ℝ) 1 • degree) =
    Complex.exp ((ExponentialCocycleQ.Constructions.ExponentialCocycle.Plane.toSSetObjEquiv
      (op ⦋1⦌) edge) w)
  congr 1
  dsimp only [edge, PeriodEdges.Constructions.SingularPeriods.vectorEdge, TopCat.toSSetObj₁Equiv,
    Equiv.symm_trans_apply, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  change _ = (Path.segment (0 : ℂ) degree)
    (TopCat.I.homeomorph.{0} (TopCat.stdSimplexHomeomorphI.{0} w))
  simp only [Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero]
  rfl

/-- The genuine de Rham integral class of the normalized logarithmic form
is the native complexification of the positive rational winding class. -/
theorem normalizedMeridianBettiClass_eq_winding :
    (normalizedMeridianBettiClass : Basic.singularCohomology C P 1) =
      RationalComplex.rationalToComplexCohomology P 1
        (-WindingNormalization.Constructions.ExponentialCocycle.universalWindingClass) := by
  let W := WindingNormalization.Constructions.ExponentialCocycle.universalWindingClass
  obtain ⟨a,ha,hr⟩ := exists_normalizedMeridianBettiCocycle_evaluate
  obtain ⟨b,hb⟩ := Representatives.singularClass_surjective Q P 1 W
  apply ha.symm.trans
  change Representatives.singularClass C P 1 a = RationalComplex.rationalToComplexCohomology P 1 (-W)
  rw [← hb, ← map_neg]
  rw [OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction.rationalToComplexCohomology_class]
  apply puncturedPlane_oneClasses_eq_of_meridian
  have h : Coefficients.simplicialEvaluation K C (smoothMeridian 1 (by norm_num)).val a.val = 1 :=
    hr 1 (by norm_num)
  rw [smoothMeridian_one_eq] at h
  rw [h]
  change 1 = Coefficients.simplicialEvaluation K C loop
    ((OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction.rationalToComplexCochain P).f 1 (-b).val)
  rw [OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction.rationalToComplexCochain_evaluation]
  change 1 = ((Coefficients.simplicialEvaluation K Q loop) (-b.val) : ℂ)
  rw [map_neg, WindingNormalization.Constructions.ExponentialCocycle.universalWindingClass_loop_evaluation b hb,
    neg_neg]
  exact Rat.cast_one.symm

theorem normalizedMeridianBettiClass_ne_zero : normalizedMeridianBettiClass ≠ 0 := by
  obtain ⟨a,ha,he⟩ := exists_normalizedMeridianBettiCocycle_evaluate
  intro hz
  have hc : Representatives.singularClass C P 1 a = Representatives.singularClass C P 1 0 :=
    ha.trans (hz.trans (map_zero _).symm)
  have h := LoopEvaluationEq.Constructions.LoopEvaluation.cocycle_evaluation_eq K C a 0 hc
    loop WindingNormalization.Constructions.ExponentialCocycle.standardLoop_closed
  have hOne := he 1 (by norm_num)
  rw [smoothMeridian_one_eq] at hOne
  change Coefficients.simplicialEvaluation K C loop a.val = 1 at hOne
  change Coefficients.simplicialEvaluation K C loop a.val =
    Coefficients.simplicialEvaluation K C loop 0 at h
  rw [hOne,map_zero] at h
  exact one_ne_zero h

/-- Degree-one ordinary cohomology of the punctured complex line
is generated by the actual logarithmic form with meridian integral one. -/
def normalizedMeridianBettiIso : ℂ ≃ₗ[ℂ] Basic.singularCohomology C P 1 := by
  let f : ℂ →ₗ[ℂ] Basic.singularCohomology C P 1 := LinearMap.toSpanSingleton ℂ _ normalizedMeridianBettiClass
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    change a • normalizedMeridianBettiClass = 0 at ha
    exact (smul_eq_zero.mp ha).resolve_right normalizedMeridianBettiClass_ne_zero
  · intro x
    obtain ⟨a,ha,hEval⟩ := exists_normalizedMeridianBettiCocycle_evaluate
    obtain ⟨b,rfl⟩ := Representatives.singularClass_surjective C P 1 x
    let c := Coefficients.simplicialEvaluation K C loop b.val
    refine ⟨c,?_⟩
    have hOne := hEval 1 (by norm_num)
    rw [smoothMeridian_one_eq] at hOne
    change Coefficients.simplicialEvaluation K C loop a.val = 1 at hOne
    have h := puncturedPlane_oneClasses_eq_of_meridian (c • a) b (by
      change Coefficients.simplicialEvaluation K C loop (c • a.val) = c
      rw [map_smul,hOne,smul_eq_mul,mul_one])
    change c • normalizedMeridianBettiClass = _
    rw [← ha,← map_smul]
    exact h

@[simp]
theorem normalizedMeridianBettiIso_apply (a : ℂ) :
    normalizedMeridianBettiIso a = a • normalizedMeridianBettiClass := rfl

/-- The rational class lifting the analytic normalized logarithmic class
has connecting image a fixed nonzero multiple of the actual normal Thom
class. The sign comes from the branch-winding convention. -/
theorem normalizedMeridianBettiClass_has_Thom_boundary :
    ∃ u : Basic.singularCohomology Q P 1,
      RationalComplex.rationalToComplexCohomology P 1 u = normalizedMeridianBettiClass ∧
      RelativeSequence.relativeCohomologyConnecting Q
        (TopCat.of ℂ) ({0}ᶜ : Set ℂ) 1 u =
          (-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
            WindingResidue.Constructions.ExponentialCocycle.planeNormalClass ∧
      WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient ≠ 0 := by
  refine ⟨-WindingNormalization.Constructions.ExponentialCocycle.universalWindingClass,
    normalizedMeridianBettiClass_eq_winding.symm, ?_,
    WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient_ne_zero⟩
  rw [map_neg]
  change -WindingResidue.Constructions.ExponentialCocycle.windingResidueClass = _
  rw [WindingResidue.Constructions.ExponentialCocycle.windingResidueClass_eq_smul_normal, neg_smul]

#print axioms puncturedPlane_oneClasses_eq_of_meridian
#print axioms normalizedMeridianBettiClass_eq_winding
#print axioms normalizedMeridianBettiIso
#print axioms normalizedMeridianBettiClass_has_Thom_boundary

end
end MumfordUpstream.LogarithmicMeridian
