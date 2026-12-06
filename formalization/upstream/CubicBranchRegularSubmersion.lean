import MumfordUpstream.RelativeRegularLevelChart
import MumfordUpstream.CubicLineAffineChartAnalytic
import MumfordUpstream.CubicProjectiveRegularChart
import MumfordUpstream.CubicBranchCertifiedZariski

/-! Every regular point of a certified cubic line has a relative
complex hypersurface chart in which projection is the base coordinate. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Filter Topology MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open Mumford.CubicDivisorTransition
open MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev v (j : Fin 6) : MvPolynomial (CubicCoefficientIndex ⊕ Fin 6) ℂ := X (.inr j)

private def fullChartPolynomial (b : Bool) : MvPolynomial (CubicCoefficientIndex ⊕ Fin 6) ℂ :=
  let A := cubicCoefficientTuple (fun i => X (.inl i))
  if b then infinityEquation A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  else finiteEquation A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

private theorem eval_fullChartPolynomial (b : Bool) (x : Fin 6 → ℂ) (a : CubicCoefficientIndex → ℂ) :
    eval (Sum.elim a x) (fullChartPolynomial b) =
      eval x (cubicAnalyticChartPolynomial (cubicCoefficientTuple a) b) := by
  have h (j : Fin 6) : eval (Sum.elim a x) (v j) = x j := eval_X _
  have he : (cubicCoefficientTuple (fun i => X (.inl i)) :
        CubicCoefficients (MvPolynomial (CubicCoefficientIndex ⊕ Fin 6) ℂ)).map (eval (Sum.elim a x)) =
      cubicCoefficientTuple a := by
    change cubicCoefficientTuple (fun i => eval (Sum.elim a x) (X (.inl i))) = cubicCoefficientTuple a
    exact congrArg cubicCoefficientTuple (funext fun i => eval_X _)
  have hC : ((cubicCoefficientTuple a).map (C : ℂ →+* MvPolynomial (Fin 6) ℂ)).map (eval x) =
      cubicCoefficientTuple a := by
    simp [CubicCoefficients.map,LinearCoefficients.map]
  cases b
  · simp only [fullChartPolynomial,Bool.false_eq_true,ite_false,cubicAnalyticChartPolynomial]
    rw [map_finiteEquation,map_finiteEquation,he,hC]
    simp only [h,eval_X]
  · simp only [fullChartPolynomial,ite_true,cubicAnalyticChartPolynomial]
    rw [map_infinityEquation,map_infinityEquation,he,hC]
    simp only [h,eval_X]

private theorem analyticAt_eval_comp {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    {ι : Type} {a : ι → T → ℂ} {x : T} (ha : ∀ i, AnalyticAt ℂ (a i) x)
    (P : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun y => eval (fun i => a i y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticAt_const (v := c) : AnalyticAt ℂ (fun _ : T => c) x)
  | add P Q hP hQ =>
    have h : (fun y => eval (fun i => a i y) (P + Q)) =
        (fun y => eval (fun i => a i y) P) + (fun y => eval (fun i => a i y) Q) := by
      funext y
      exact map_add _ _ _
    rw [h]
    exact hP.add hQ
  | mul_X P i hP =>
    have h : (fun y => eval (fun i => a i y) (P * X i)) =
        (fun y => eval (fun i => a i y) P) * a i := by
      funext y
      simp only [map_mul,eval_X,Pi.mul_apply]
    rw [h]
    exact hP.mul (ha i)

private theorem branchLine_coefficients_analytic_extension
    {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters) :
    ∃ a : CubicCoefficientIndex → ℂ → ℂ, ∀ (i : CubicCoefficientIndex) (s : S),
      AnalyticAt ℂ (a i) s.val ∧ a i s.val = cubicCoefficientCoordinates
        (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma) i := by
  let a (s : S) := branchLineFromWitness q s.val
  have hCert (s : S) : (a s).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    (hGood s.val s.property).2
  choose h₀ h₁ hA hdet _hOpen using hCert
  let u (s : S) := framedConfigurationPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
  let f (i : CubicCoefficientIndex) : polynomialQuotientRing a :=
    ⟨fun s => u s (coefficientCoordinates framedCoefficients i),
      framedConfigurationPoint_isPolynomialQuotient a (fun s => (hGood s.val s.property).1) h₀ h₁ hA hdet _⟩
  choose A hAeval hAnalytic using fun i => branchLine_quotient_has_analytic_extension q (f i)
  refine ⟨A,fun i s => ⟨hAnalytic i s,(hAeval i s).trans ?_⟩⟩
  change u s (coefficientCoordinates framedCoefficients i) = coefficientCoordinates
    (coefficients (a s).rows (a s).gamma) i
  rw [← coefficientCoordinates_map,framedConfigurationPoint_coefficients _ _ _ _ _ _]

private theorem jointChartEquation_analytic {p : Fin 5} {b : Bool}
    {A : CubicCoefficientIndex → ℂ → ℂ} {s : ℂ} {x : ProjectivePatchIndex p → ℂ}
    (hA : ∀ i, AnalyticAt ℂ (A i) s) : AnalyticAt ℂ
      (fun w : ℂ × (ProjectivePatchIndex p → ℂ) =>
        eval (Sum.elim (fun i => A i w.1) (dehomogenizedLift p w.2)) (fullChartPolynomial b)) (s,x) := by
  let I := ProjectivePatchIndex p
  let a (i : CubicCoefficientIndex ⊕ Fin 6) (w : ℂ × (I → ℂ)) :=
    Sum.elim (fun i => A i w.1) (dehomogenizedLift p w.2) i
  have ha' : ∀ i, AnalyticAt ℂ (a i) (s,x) := by
    intro i
    rcases i with j | k
    · exact AnalyticAt.comp (g := A j) (f := Prod.fst) (hA j) analyticAt_fst
    · by_cases h : k = p.succ
      · have he : a (.inr k) = fun _ => (1 : ℂ) := by
          funext w
          simp [a,dehomogenizedLift,h]
        rw [he]
        exact analyticAt_const
      · have he : a (.inr k) = fun w => w.2 ⟨k,h⟩ := by
          funext w
          simp [a,dehomogenizedLift,h]
        rw [he]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) ⟨k,h⟩).analyticAt x).comp
          (analyticAt_snd (p := (s,x)))
  exact analyticAt_eval_comp ha' (fullChartPolynomial b)

/-- Jointly holomorphic equations for the entire moving family in the
ten actual affine charts of the fixed projective bundle. -/
theorem branchLine_has_joint_analytic_projective_equations
    {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters) :
    ∃ F : ∀ (_ : Bool) (p : Fin 5), ℂ × (ProjectivePatchIndex p → ℂ) → ℂ,
      ∀ (b : Bool) (p : Fin 5) (s : S) (x : ProjectivePatchIndex p → ℂ),
        AnalyticAt ℂ (F b p) (s.val,x) ∧
        F b p (s.val,x) = eval (dehomogenizedLift p x) (cubicAnalyticChartPolynomial
          (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma) b) := by
  obtain ⟨A,hA⟩ := branchLine_coefficients_analytic_extension q hGood
  let F (b : Bool) (p : Fin 5) (w : ℂ × (ProjectivePatchIndex p → ℂ)) :=
    eval (Sum.elim (fun i => A i w.1) (dehomogenizedLift p w.2)) (fullChartPolynomial b)
  refine ⟨F,fun b p s x => ⟨jointChartEquation_analytic (fun i => (hA i s).1),?_⟩⟩
  dsimp only [F]
  rw [eval_fullChartPolynomial,funext (fun i => (hA i s).2),cubicCoefficientTuple_coordinates]

theorem branchLine_regular_has_relativeChart_analytic
    {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters)
    (s : S) (z : CompactAmbient)
    (hz : z ∈ cubicAnalyticLocus (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma))
    (hJ : z ∉ cubicProjectiveJacobianLocus
      (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma)) :
    ∃ (b : Bool) (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) (i : ProjectivePatchIndex p)
      (U : OpenPartialHomeomorph (ℂ × (ProjectivePatchIndex p → ℂ)) (ℂ × (ProjectivePatchIndex p → ℂ))),
      projectivePatchMap b p x = z ∧ (s.val,x) ∈ U.source ∧
      AnalyticAt ℂ (U : ℂ × (ProjectivePatchIndex p → ℂ) → ℂ × (ProjectivePatchIndex p → ℂ)) (s.val,x) ∧
      AnalyticAt ℂ (U.symm : ℂ × (ProjectivePatchIndex p → ℂ) → ℂ × (ProjectivePatchIndex p → ℂ)) (U (s.val,x)) ∧
      ∀ (t : S) (w : ProjectivePatchIndex p → ℂ), (U (t.val,w)).1 = t.val ∧
        ((U (t.val,w)).2 i = 0 ↔ projectivePatchMap b p w ∈
          cubicAnalyticLocus (coefficients (branchLineFromWitness q t.val).rows (branchLineFromWitness q t.val).gamma)) := by
  classical
  let B (t : S) := coefficients (branchLineFromWitness q t.val).rows (branchLineFromWitness q t.val).gamma
  obtain ⟨A,hA⟩ := branchLine_coefficients_analytic_extension q hGood
  have hChart : ∃ a, z ∈ (ambientAnalyticChart a).source ∧
      ¬∀ j, eval (dehomogenizedLift a.2 (modelToPatch a.2 (ambientAnalyticChart a z)))
        (pderiv j (cubicAnalyticChartPolynomial (B s) a.1)) = 0 := by
    by_contra hNo
    apply hJ
    apply (mem_cubicProjectiveJacobianLocus (B s) z).mpr
    intro a ha
    exact ⟨hz a ha,by by_contra h; exact hNo ⟨a,ha,h⟩⟩
  obtain ⟨⟨b,p⟩,ha,hreg⟩ := hChart
  let I := ProjectivePatchIndex p
  let x := modelToPatch p (ambientAnalyticChart (b,p) z)
  let P := cubicAnalyticChartPolynomial (B s) b
  let F (w : ℂ × (I → ℂ)) := eval (Sum.elim (fun i => A i w.1) (dehomogenizedLift p w.2)) (fullChartPolynomial b)
  have hF (t : S) (w : I → ℂ) : F (t.val,w) =
      eval (dehomogenizedLift p w) (cubicAnalyticChartPolynomial (B t) b) := by
    dsimp only [F]
    rw [eval_fullChartPolynomial,funext (fun i => (hA i t).2),cubicCoefficientTuple_coordinates]
  have hFa : AnalyticAt ℂ F (s.val,x) := jointChartEquation_analytic (fun i => (hA i s).1)
  have hP : projectivePatchMap b p x = z := by
    change ambientChartParametrization (b,p) (ambientAnalyticChart (b,p) z) = z
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart (b,p)).left_inv ha
  have hz0 : eval (dehomogenizedLift p x) P = 0 := hz (b,p) ha
  have hEuler := cubicAnalyticChartPolynomial_fibreEuler (B s) b (dehomogenizedLift p x)
  rw [show cubicAnalyticChartPolynomial (B s) b = P from rfl,hz0,mul_zero] at hEuler
  let L := fderiv ℂ (fun w => F (s.val,w)) x
  have hLnonzero : L ≠ 0 := by
    have he : (fun w => F (s.val,w)) = fun w => eval (dehomogenizedLift p w) P := funext (hF s)
    change ¬ fderiv ℂ (fun w => F (s.val,w)) x = 0
    rw [he]
    exact fun h0 => hreg ((dehomogenizedPolynomial_fderiv_zero_iff p P x hEuler).mp h0)
  have hd : HasStrictFDerivAt (fun w => F (s.val,w)) L x := by
    apply (AnalyticAt.hasStrictFDerivAt ?_)
    exact hFa.comp ((analyticAt_const (v := s.val)).prod analyticAt_id)
  have hi : ∃ i : I, L (Pi.single i 1) ≠ 0 := by
    by_contra! h
    apply hLnonzero
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℂ I).ext
    intro j
    rw [Pi.basisFun_apply]
    change L (Pi.single j 1) = 0
    exact h j
  obtain ⟨i,hi⟩ := hi
  obtain ⟨U,hU,hE,hUanalytic,hI⟩ := exists_relativeRegularLevelChart_analytic F s.val x i hFa hd hi
  refine ⟨b,p,x,i,U,hP,hU,hUanalytic,hI,fun t w => ⟨(hE (t.val,w)).1,?_⟩⟩
  rw [(hE (t.val,w)).2,hF]
  exact (projectivePatchMap_mem_cubicAnalyticLocus_iff (B t) b p w).symm

theorem branchLine_regular_has_relativeChart
    {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters)
    (s : S) (z : CompactAmbient)
    (hz : z ∈ cubicAnalyticLocus (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma))
    (hJ : z ∉ cubicProjectiveJacobianLocus
      (coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma)) :
    ∃ (b : Bool) (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) (i : ProjectivePatchIndex p)
      (U : OpenPartialHomeomorph (ℂ × (ProjectivePatchIndex p → ℂ)) (ℂ × (ProjectivePatchIndex p → ℂ))),
      projectivePatchMap b p x = z ∧ (s.val,x) ∈ U.source ∧
      AnalyticAt ℂ (U.symm : ℂ × (ProjectivePatchIndex p → ℂ) → ℂ × (ProjectivePatchIndex p → ℂ)) (U (s.val,x)) ∧
      ∀ (t : S) (w : ProjectivePatchIndex p → ℂ), (U (t.val,w)).1 = t.val ∧
        ((U (t.val,w)).2 i = 0 ↔ projectivePatchMap b p w ∈
          cubicAnalyticLocus (coefficients (branchLineFromWitness q t.val).rows (branchLineFromWitness q t.val).gamma)) := by
  obtain ⟨b,p,x,i,U,hP,hU,_,hI,h⟩ := branchLine_regular_has_relativeChart_analytic q hGood s z hz hJ
  exact ⟨b,p,x,i,U,hP,hU,hI,h⟩

#print axioms branchLine_regular_has_relativeChart_analytic
#print axioms branchLine_regular_has_relativeChart
#print axioms branchLine_has_joint_analytic_projective_equations

end
end MumfordUpstream.CubicAmbientTopology
