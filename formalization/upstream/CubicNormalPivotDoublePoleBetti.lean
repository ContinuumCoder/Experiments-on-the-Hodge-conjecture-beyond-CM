import MumfordUpstream.CubicNormalPivotBetti
import MumfordUpstream.LogarithmicDoublePoleReduction

/-! Reduction of the actual double pole on the regular compact cubic
chart, preserving its ordinary smooth de Rham–Betti class. -/

namespace MumfordUpstream.CubicCompactPivotChart

open CategoryTheory Matrix MvPolynomial Set TopologicalSpace
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicAmbientTopology (cubicAnalyticChartPolynomial)
open MumfordUpstream.LogarithmicMeridian
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

private abbrev V (p : Fin 5) := PivotIndex p → ℂ

/-- The complement of the normal coordinate hyperplane inside a
regular compact pivot neighborhood, as an open of the coordinate space. -/
def pivotNonzeroSubchart (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) : Opens (V p) :=
  ⟨{y | y ∈ W ∧ y j ≠ 0},
    W.isOpen.inter (isOpen_ne_fun (continuous_apply j) continuous_const)⟩

private theorem pivot_basis_zero (p : Fin 5) (j : PivotIndex p) :
    ∃ b : Module.Basis (Fin 5) ℂ (V p), b 0 = Pi.single j 1 := by
  let o := pivotCoordinateOrder p
  let s := Equiv.swap (0 : Fin 5) (o j)
  refine ⟨(Pi.basisFun ℂ (PivotIndex p)).reindex (o.trans s),?_⟩
  rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
  have hi : (o.trans s).symm 0 = j := by
    simp [o,s]
  rw [hi]

/-- The closed form with denominator (P^2) in the native compact
pivot chart represents the same Betti class as the simple pole whose
coefficient is the normal derivative of the transported numerator.
Evaluation of the double pole includes the variable inverse Jacobian. -/
theorem exists_compactPivot_doublePole_BettiReduction
    (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0)
    (hreg : ¬ ∀ i, eval (dehomogenizedLift p u) (pderiv i (cubicAnalyticChartPolynomial A b)) = 0)
    (N : MvPolynomial (PivotIndex p) ℂ) :
    let P := pivotPolynomial A b p
    let x := pivotCoordinates p u
    ∃ (j : PivotIndex p) (e : OpenPartialHomeomorph (V p) (V p)) (W : Opens (V p))
      (g : V p → ℂ),
      let U := pivotNonzeroSubchart p j W
      ∃ (double simple : ManifoldDeRham.manifoldClosedForms (V p) U 5),
        x ∈ e.source ∧ normalPivot P j x ∈ W ∧
        (∀ y ∈ (W : Set (V p)), ∀ t ∈ Icc (0:ℝ) 1,
          Function.update y j (t • y j) ∈ W) ∧
        (∀ y ∈ W, eval (e.symm y) P = y j) ∧
        AnalyticOnNhd ℂ g W ∧
        (∀ (y : U) (v : Fin 5 → TangentSpace 𝓘(ℝ, V p) y),
          double.val y v =
            (eval (e.symm y.val) N / (eval (e.symm y.val) P)^2) *
            (Matrix.of (fun k : PivotIndex p =>
              fderiv ℝ (e.symm : V p → V p) y.val
                (OpenEquivalence.openTangentEquiv y (v (pivotCoordinateOrder p k))))).det) ∧
        (∀ (y : U) (v : Fin 5 → TangentSpace 𝓘(ℝ, V p) y),
          simple.val y v = fderiv ℂ g y.val (Pi.single j 1) / y.val j *
            pivotCoordinateVolume p (fun i => OpenEquivalence.openTangentEquiv y (v i))) ∧
        smoothClosedFormBettiClass 5 double = smoothClosedFormBettiClass 5 simple := by
  obtain ⟨j,e,W,g,hx,hy,_,hW,_,hg,hNormal,hVol⟩ :=
    exists_compactPivot_simplePole_normalVolume A b p u hz hreg N
  let U := pivotNonzeroSubchart p j W
  let P := pivotPolynomial A b p
  let w : V p →L[ℂ] ℂ := ContinuousLinearMap.proj j
  obtain ⟨basis,hbasis⟩ := pivot_basis_zero p j
  have hw : w (basis 0) = 1 := by rw [hbasis]; simp [w]
  have hu : ∀ z ∈ (U : Set (V p)), w z ≠ 0 := fun z hz => hz.2
  obtain ⟨double,simple,hDouble,hSimple,hClass⟩ := exists_scalarDoublePole_BettiReduction
    (n := 4) U basis (pivotCoordinateVolume p) w hw hu g (fun z hz => hg z hz.1)
  refine ⟨j,e,W,g,double,simple,hx,hy,hW,hNormal,hg,?_,?_,hClass⟩
  · intro y v
    let z := fun i => OpenEquivalence.openTangentEquiv y (v i)
    let vz := z ∘ pivotCoordinateOrder p
    have he : vz ∘ (pivotCoordinateOrder p).symm = z := by funext i; simp [vz]
    have hVolume := pivotCoordinateVolume_apply p vz
    rw [he] at hVolume
    have hOriginal := hVol y.val y.property.1 vz
    rw [hNormal y.val y.property.1] at hOriginal
    rw [hDouble,hNormal y.val y.property.1]
    change (g y.val / (y.val j)^2) * pivotCoordinateVolume p z =
      (eval (e.symm y.val) N / (y.val j)^2) *
        (Matrix.of (fun k : PivotIndex p => fderiv ℝ (e.symm : V p → V p) y.val (vz k))).det
    rw [hVolume]
    refine (Eq.trans ?_ ((congrArg (fun c : ℂ => c / y.val j) hOriginal).symm.trans ?_))
    · simp only [div_eq_mul_inv, pow_two, _root_.mul_inv_rev]
      ring
    · simp only [div_eq_mul_inv, pow_two, _root_.mul_inv_rev]
      ring
  · intro y v
    simpa only [hbasis,w,ContinuousLinearMap.proj_apply] using hSimple y v

#print axioms exists_compactPivot_doublePole_BettiReduction

private theorem scalarTopForm_pullback_eval {n : ℕ}
    {X : Type} [TopologicalSpace X] {p : Fin 5} [ChartedSpace (V p) X]
    [IsManifold 𝓘(ℝ,V p) ∞ X] {W : Opens (V p)} (f : X → W)
    (hf : ContMDiff 𝓘(ℝ,V p) 𝓘(ℝ,V p) ∞ f)
    (B : (V p) [⋀^Fin n]→L[ℂ] ℂ)
    (g : V p → ℂ) (hg : ContDiffOn ℝ ∞ g W) (x : X)
    (v : Fin n → TangentSpace 𝓘(ℝ,V p) x) :
    (Algebra.SmoothManifoldForm.pullback f hf (scalarTopForm W B g hg)) x v =
      g (f x).val * B (fun i =>
        OpenEquivalence.openTangentEquiv (f x) (mfderiv 𝓘(ℝ,V p) 𝓘(ℝ,V p) f x (v i))) := by
  unfold scalarTopForm
  rw [Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    OpenEquivalence.smoothOpenManifoldEquiv_apply,OpenD.SmoothOpenForm.ofRaw_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply]
  rfl

private def doublePoleNormalMap (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) :
    TopCat.of W ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun x => x.val j,(continuous_apply j).comp continuous_subtype_val⟩

private theorem doublePoleNormalMap_mapsTo (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) :
    MapsTo (doublePoleNormalMap p j W) (pivotPuncturedOpen p j W : Set W) ({0}ᶜ : Set ℂ) :=
  fun _ hx => hx

/-- The ordinary relative Betti residue of the actual compact cubic
double pole at a regular point. The chart map to the punctured
normal model and its variable Jacobian act on the actual smooth
representative, and the residue is the closed form on the zero
normal section of the reduced numerator. -/
theorem exists_compactPivot_doublePole_localBettiResidue
    (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0)
    (hreg : ¬ ∀ i, eval (dehomogenizedLift p u) (pderiv i (cubicAnalyticChartPolynomial A b)) = 0)
    (N : MvPolynomial (PivotIndex p) ℂ) :
    let P := pivotPolynomial A b p
    let x := pivotCoordinates p u
    ∃ (j : PivotIndex p) (e : OpenPartialHomeomorph (V p) (V p)) (W : Opens (V p)),
      let U := pivotPuncturedOpen p j W
      let h := doublePoleNormalMap p j W
      let hU := doublePoleNormalMap_mapsTo p j W
      ∃ (form : ManifoldDeRham.manifoldClosedForms (V p) U 5)
        (residue : ManifoldDeRham.manifoldClosedForms (V p) W 4),
      x ∈ e.source ∧ normalPivot P j x ∈ W ∧
      (∀ y ∈ W, eval (e.symm y) P = y j) ∧
      (∀ (y : U) (v : Fin 5 → TangentSpace 𝓘(ℝ,V p) y),
        form.val y v =
          (eval (e.symm y.val.val) N / (eval (e.symm y.val.val) P)^2) *
            (Matrix.of (fun k : PivotIndex p =>
              fderiv ℝ (e.symm : V p → V p) y.val.val
                (OpenEquivalence.openTangentEquiv y.val
                  (mfderiv 𝓘(ℝ,V p) 𝓘(ℝ,V p) (Subtype.val : U → W) y
                    (v (pivotCoordinateOrder p k)))))).det) ∧
      RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) (TopCat.of W) (U : Set W) 5
        (smoothClosedFormBettiClass (E := V p) (X := ↥U) 5 form) =
        RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup (R := ℂ)
          (TopCat.of W) (U : Set W) 2 4
          (rationalToComplexRelativeCohomology (TopCat.of W) (U : Set W) 2
            ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
              RelativeSequence.relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) h hU 2
                WindingResidue.Constructions.ExponentialCocycle.planeNormalClass))
          (smoothClosedFormBettiClass 4 residue) := by
  obtain ⟨j,e,W,g,double,simple,hx,hy,hW,hNormal,hg,hDouble,hSimple,hClass⟩ :=
    exists_compactPivot_doublePole_BettiReduction A b p u hz hreg N
  let U₀ := pivotNonzeroSubchart p j W
  let U := pivotPuncturedOpen p j W
  let P := pivotPolynomial A b p
  let f (y : U) : U₀ := ⟨y.val.val,y.val.property,y.property⟩
  let i := (Subtype.val : U → W)
  have hi : ContMDiff 𝓘(ℝ,V p) 𝓘(ℝ,V p) ∞ i := contMDiff_subtype_val
  have hf : ContMDiff 𝓘(ℝ,V p) 𝓘(ℝ,V p) ∞ f := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact (contMDiff_subtype_val (U := W)).comp hi
  let F := ClosedPullback.manifoldClosedFormsPullback f hf 5
  let g' := fun y => fderiv ℂ g y (Pi.single j 1)
  have hg' : AnalyticOnNhd ℂ g' W := analyticOnNhd_normalDerivative hg (Pi.single j 1)
  obtain ⟨k,hk,hkHol,hSplit⟩ := exists_holomorphic_pivotQuotient j W hW g' hg'
  have hDim : Module.finrank ℂ (V p) < 5 + 1 := by
    rw [Module.finrank_fintype_fun_eq_card]
    fin_cases p <;> decide
  let regular : ManifoldDeRham.manifoldClosedForms (V p) W 5 :=
    ⟨scalarTopForm W (pivotCoordinateVolume p) k hk,
      scalarTopForm_closed W (pivotCoordinateVolume p) k hk hkHol hDim⟩
  obtain ⟨log,residue,hLog,hRel⟩ := exists_pivotNormal_logarithmicBettiResidue p j W
    (fun y hy' => by simpa only [zero_smul] using hW y hy' 0 ⟨le_rfl,zero_le_one⟩) g' hg' regular
  let B := pivotCoordinateVolume p
  let t₀ (y : U) (v : TangentSpace 𝓘(ℝ,V p) y) :=
    OpenEquivalence.openTangentEquiv (f y) (mfderiv 𝓘(ℝ,V p) 𝓘(ℝ,V p) f y v)
  let t (y : U) (v : TangentSpace 𝓘(ℝ,V p) y) :=
    OpenEquivalence.openTangentEquiv y.val (mfderiv 𝓘(ℝ,V p) 𝓘(ℝ,V p) i y v)
  have hTangent (y : U) (v : TangentSpace 𝓘(ℝ,V p) y) : t₀ y v = t y v := by
    let iW := (Subtype.val : W → V p)
    let i₀ := (Subtype.val : U₀ → V p)
    have hiW : ContMDiff 𝓘(ℝ,V p) 𝓘(ℝ,V p) ∞ iW := contMDiff_subtype_val
    have hi₀ : ContMDiff 𝓘(ℝ,V p) 𝓘(ℝ,V p) ∞ i₀ := contMDiff_subtype_val
    have h₀ := mfderiv_comp (I := 𝓘(ℝ,V p)) (I' := 𝓘(ℝ,V p)) (I'' := 𝓘(ℝ,V p)) y
      (hi₀.mdifferentiable (by simp) (f y)) (hf.mdifferentiable (by simp) y)
    have h₁ := mfderiv_comp (I := 𝓘(ℝ,V p)) (I' := 𝓘(ℝ,V p)) (I'' := 𝓘(ℝ,V p)) y
      (hiW.mdifferentiable (by simp) (i y)) (hi.mdifferentiable (by simp) y)
    have hComp : i₀ ∘ f = iW ∘ i := rfl
    rw [hComp,h₁] at h₀
    exact congrArg (fun l : V p →L[ℝ] V p => l v) h₀.symm
  have hSimplePullback : F simple = log := by
    apply Subtype.ext
    apply Algebra.SmoothManifoldForm.ext
    intro y
    apply ContinuousAlternatingMap.ext
    intro v
    change (Algebra.SmoothManifoldForm.pullback f hf simple.val) y v = log.val y v
    rw [Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      hSimple, hLog]
    change g' y.val.val / y.val.val j * B (fun k => t₀ y (v k)) =
      g' (Function.update y.val.val j 0) / y.val.val j * B (fun k => t y (v k)) +
        (Algebra.SmoothManifoldForm.pullback i hi (scalarTopForm W B k hk)) y v
    simp only [hTangent]
    rw [scalarTopForm_pullback_eval i hi B k hk y v,← add_mul]
    apply congrArg (fun a : ℂ => a * B (fun k => t y (v k)))
    have hEq : g' y.val.val = g' (Function.update y.val.val j 0) + y.val.val j * k y.val.val := by
      have hh := hSplit y.val.val y.val.property
      linear_combination hh
    rw [hEq,add_div,mul_comm (y.val.val j),mul_div_cancel_right₀ _ y.property]
  have hBetti : smoothClosedFormBettiClass 5 (F double) = smoothClosedFormBettiClass 5 log := by
    rw [← hSimplePullback]
    change smoothClosedFormBettiClass 5 (ClosedPullback.manifoldClosedFormsPullback f hf 5 double) =
      smoothClosedFormBettiClass 5 (ClosedPullback.manifoldClosedFormsPullback f hf 5 simple)
    rw [smoothClosedFormBettiClass_pullback,smoothClosedFormBettiClass_pullback,hClass]
  refine ⟨j,e,W,F double,residue,hx,hy,hNormal,?_,?_⟩
  · intro y v
    change (Algebra.SmoothManifoldForm.pullback f hf double.val) y v = _
    rw [Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,hDouble]
    change _ * (Matrix.of (fun k : PivotIndex p =>
      fderiv ℝ (e.symm : V p → V p) y.val.val (t₀ y (v (pivotCoordinateOrder p k))))).det = _
    simp only [hTangent] <;> rfl
  · rw [hBetti]
    exact hRel

#print axioms exists_compactPivot_doublePole_localBettiResidue

end
end MumfordUpstream.CubicCompactPivotChart
