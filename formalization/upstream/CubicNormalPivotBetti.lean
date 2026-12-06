import MumfordUpstream.CubicNormalPivotResidue
import MumfordUpstream.LogarithmicProductGeometry

/-! Put the regular cubic pivot equation first in the actual determinant
volume and retain the induced orientation on the tangential form. -/

namespace MumfordUpstream.CubicCompactPivotChart

open CategoryTheory Matrix MvPolynomial Set TopologicalSpace
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicAmbientTopology (cubicAnalyticChartPolynomial)
open MumfordUpstream.LogarithmicMeridian
open OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

private abbrev V (p : Fin 5) := PivotIndex p → ℂ
private abbrev T (p : Fin 5) (j : PivotIndex p) := {k : PivotIndex p // k ≠ j} → ℂ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private def normalPermutation (p : Fin 5) (j : PivotIndex p) : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 (pivotCoordinateOrder p j)

/-- The orientation sign of moving the normal coordinate to the first
covector slot. -/
def pivotNormalSign (p : Fin 5) (j : PivotIndex p) : ℂ :=
  if pivotCoordinateOrder p j = 0 then 1 else -1

private theorem pivotNormalSign_mul_self (p : Fin 5) (j : PivotIndex p) :
    pivotNormalSign p j * pivotNormalSign p j = 1 := by
  unfold pivotNormalSign
  split <;> simp

private def normalFirstIndex (p : Fin 5) (j : PivotIndex p) (i : Fin 5) : PivotIndex p :=
  (pivotCoordinateOrder p).symm (normalPermutation p j i)

private theorem normalFirstIndex_zero (p : Fin 5) (j : PivotIndex p) :
    normalFirstIndex p j 0 = j := by
  simp [normalFirstIndex,normalPermutation]

private theorem normalFirstIndex_succ_ne (p : Fin 5) (j : PivotIndex p) (i : Fin 4) :
    normalFirstIndex p j i.succ ≠ j := by
  intro h
  have h' : normalFirstIndex p j i.succ = normalFirstIndex p j 0 :=
    h.trans (normalFirstIndex_zero p j).symm
  have hi := ((normalPermutation p j).trans (pivotCoordinateOrder p).symm).injective h'
  exact (Fin.succ_ne_zero i) hi

private def tangentProjection (p : Fin 5) (j : PivotIndex p) : V p →L[ℂ] T p j :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.val

private def tangentFrame (p : Fin 5) (j : PivotIndex p) (i : Fin 4) : T p j →L[ℂ] ℂ :=
  ContinuousLinearMap.proj ⟨normalFirstIndex p j i.succ, normalFirstIndex_succ_ne p j i⟩

private theorem normalFirstVolume_eq (p : Fin 5) (j : PivotIndex p)
    (v : Fin 5 → V p) :
    wedgeCovectors ℂ (V p) (Fin.addCases
        (fun _ : Fin 1 => ContinuousLinearMap.proj j)
        (fun i : Fin 4 => (tangentFrame p j i).comp (tangentProjection p j))) v =
      pivotNormalSign p j * pivotCoordinateVolume p v := by
  let o := pivotCoordinateOrder p
  let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of (fun i k => v k (o.symm i))
  let s := normalPermutation p j
  let l : Fin 5 → V p →L[ℂ] ℂ := fun i =>
    Fin.addCases (motive := fun _ : Fin (1+4) => V p →L[ℂ] ℂ)
      (fun _ : Fin 1 => ContinuousLinearMap.proj j)
      (fun k : Fin 4 => (tangentFrame p j k).comp (tangentProjection p j)) i
  have hM : (Matrix.of (fun i k : Fin 5 => l i (v k))) = M.submatrix s id := by
    apply Matrix.ext
    intro i k
    induction i using Fin.cases with
    | zero =>
      have h0 : (0 : Fin 5) = Fin.castAdd 4 (0 : Fin 1) := by decide
      rw [h0, Matrix.of_apply]
      dsimp only [l]
      rw [Fin.addCases_left]
      change v k j = v k (normalFirstIndex p j 0)
      rw [normalFirstIndex_zero]
    | succ t =>
      have hs : t.succ = Fin.natAdd 1 t := by apply Fin.ext; simp [Nat.add_comm]
      rw [hs,Matrix.of_apply]
      dsimp only [l]
      rw [Fin.addCases_right]
      change v k (normalFirstIndex p j t.succ) = v k (normalFirstIndex p j (Fin.natAdd 1 t))
      rw [hs]
  have hV : pivotCoordinateVolume p v = M.det := by
    have hv := pivotCoordinateVolume_apply p (v ∘ o)
    have he : (v ∘ o) ∘ o.symm = v := by funext i; simp
    rw [he] at hv
    rw [hv,← Matrix.det_transpose M]
    have hEq : M.transpose = (Matrix.of (v ∘ o)).submatrix o.symm o.symm := by
      ext i k
      change v i (o.symm k) = v (o (o.symm i)) (o.symm k)
      rw [o.apply_symm_apply]
    rw [hEq, Matrix.det_submatrix_equiv_self]
  change wedgeCovectors ℂ (V p) l v = _
  rw [wedgeCovectors_apply_eq_det,hM,Matrix.det_permute,hV]
  have hSign : ((Equiv.Perm.sign s : ℤ) : ℂ) = pivotNormalSign p j := by
    unfold s normalPermutation pivotNormalSign
    rw [Equiv.Perm.sign_swap']
    by_cases h : o j = 0
    · have h0 : (0 : Fin 5) = pivotCoordinateOrder p j := h.symm
      have h1 : pivotCoordinateOrder p j = 0 := h
      rw [ite_eq_left h0, ite_eq_left h1]
      norm_num
    · have h0 : (0 : Fin 5) ≠ pivotCoordinateOrder p j := Ne.symm h
      have h1 : pivotCoordinateOrder p j ≠ 0 := h
      rw [ite_eq_right h0, ite_eq_right h1]
      norm_num
  rw [hSign]

#print axioms normalFirstVolume_eq

private def normalCoordinate (p : Fin 5) (j : PivotIndex p) : V p →L[ℂ] ℂ :=
  ContinuousLinearMap.proj j

private def zeroSection (p : Fin 5) (j : PivotIndex p) : T p j →L[ℂ] V p :=
  ContinuousLinearMap.pi fun i =>
    if h : i = j then 0 else ContinuousLinearMap.proj ⟨i,h⟩

private theorem zeroSection_projection (p : Fin 5) (j : PivotIndex p) (y : V p) :
    zeroSection p j (tangentProjection p j y) = Function.update y j 0 := by
  funext i
  by_cases h : i = j
  · subst i
    change (if h : j = j then (0 : T p j →L[ℂ] ℂ) else ContinuousLinearMap.proj ⟨j,h⟩)
      (tangentProjection p j y) = _
    rw [dite_eq_left rfl,_root_.zero_apply,Function.update_self]
  · change (if hn : i = j then (0 : T p j →L[ℂ] ℂ) else ContinuousLinearMap.proj ⟨i,hn⟩)
      (tangentProjection p j y) = _
    rw [dite_eq_right h,Function.update_of_ne h]
    rfl

/-- The punctured neighborhood for the literal pivot coordinate. -/
def pivotPuncturedOpen (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) : Opens W :=
  ⟨{x | x.val j ≠ 0},isOpen_ne_fun ((continuous_apply j).comp continuous_subtype_val) continuous_const⟩

private def tangentOpen (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) : Opens (T p j) :=
  ⟨(zeroSection p j) ⁻¹' W,W.isOpen.preimage (zeroSection p j).continuous⟩

private def pivotNormalMap (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) :
    TopCat.of W ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun x => x.val j,(continuous_apply j).comp continuous_subtype_val⟩

private theorem pivotNormalMap_mapsTo (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) :
    Set.MapsTo (pivotNormalMap p j W) (pivotPuncturedOpen p j W : Set W) ({0}ᶜ : Set ℂ) :=
  fun _ hx => hx

private theorem pivotTangentDimension (p : Fin 5) (j : PivotIndex p) : Module.finrank ℂ (T p j) < 4 + 1 := by
  have : Unique {i : PivotIndex p // i = j} :=
    { default := ⟨j,rfl⟩
      uniq := fun i => Subtype.ext i.property }
  have hOne : Fintype.card {i : PivotIndex p // i = j} = 1 := Fintype.card_unique
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_subtype_compl (fun i : PivotIndex p => i = j),
    hOne,Fintype.card_congr (pivotCoordinateOrder p),Fintype.card_fin]
  decide

/-- The genuine normalized meridian wedge for a regular pivot chart.
The orientation sign is applied to the residue on the zero section,
and it cancels the transposition bringing the normal direction first. -/
theorem exists_pivotNormal_logarithmicBettiResidue
    (p : Fin 5) (j : PivotIndex p) (W : Opens (V p))
    (hW : ∀ y ∈ (W : Set (V p)), Function.update y j 0 ∈ W)
    (g : V p → ℂ) (hg : AnalyticOnNhd ℂ g W)
    (regular : ManifoldDeRham.manifoldClosedForms (V p) W 5) :
    let U := pivotPuncturedOpen p j W
    let h := pivotNormalMap p j W
    let hU := pivotNormalMap_mapsTo p j W
    ∃ (form : ManifoldDeRham.manifoldClosedForms (V p) U 5)
      (residue : ManifoldDeRham.manifoldClosedForms (V p) W 4),
      (∀ (x : U) (v : Fin 5 → TangentSpace 𝓘(ℝ, V p) x),
        form.val x v =
          (g (Function.update x.val.val j 0) / x.val.val j) *
            pivotCoordinateVolume p
              (fun i => OpenEquivalence.openTangentEquiv x.val
                (mfderiv 𝓘(ℝ, V p) 𝓘(ℝ, V p) (Subtype.val : U → W) x (v i))) +
          (Algebra.SmoothManifoldForm.pullback (Subtype.val : U → W)
            (contMDiff_subtype_val (U := U)) regular.val) x v) ∧
      RelativeSequence.relativeCohomologyConnecting C (TopCat.of W) (U : Set W) 5
        (smoothClosedFormBettiClass (E := V p) (X := ↥U) 5 form) =
        RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup (R := ℂ)
          (TopCat.of W) (U : Set W) 2 4
          (rationalToComplexRelativeCohomology (TopCat.of W) (U : Set W) 2
            ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
              RelativeSequence.relativeSingularCohomologyMap Q h hU 2
                WindingResidue.Constructions.ExponentialCocycle.planeNormalClass))
          (smoothClosedFormBettiClass 4 residue) := by
  let U := pivotPuncturedOpen p j W
  let h := pivotNormalMap p j W
  let hU := pivotNormalMap_mapsTo p j W
  let D := tangentOpen p j W
  let π := tangentProjection p j
  let normal := normalCoordinate p j
  let r (x : W) : D := ⟨π x.val, by
    change zeroSection p j (tangentProjection p j x.val) ∈ W
    rw [zeroSection_projection]
    exact hW _ x.property⟩
  have hr : ContMDiff 𝓘(ℝ, V p) 𝓘(ℝ, T p j) ∞ r := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact (π.restrictScalars ℝ).contDiff.contMDiff.comp contMDiff_subtype_val
  let f := logarithmicEquationRestriction h U hU
  have hf : ContMDiff 𝓘(ℝ, V p) 𝓘(ℝ, ℂ) ∞ f := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact ((normal.restrictScalars ℝ).contDiff.contMDiff.comp
      (contMDiff_subtype_val (U := W))).comp (contMDiff_subtype_val (U := U))
  let L := tangentFrame p j
  let a (z : T p j) := κ * pivotNormalSign p j * g (zeroSection p j z)
  have hA : AnalyticOnNhd ℂ a D := fun z hz =>
    analyticAt_const.mul ((hg _ hz).comp ((zeroSection p j).analyticAt z))
  have ha : ContDiffOn ℝ ∞ a D := fun z hz =>
    ((hA _ hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hHol : DifferentiableOn ℂ a D := fun z hz =>
    (hA _ hz).differentiableAt.differentiableWithinAt
  obtain ⟨form,alpha,hEval,hBetti⟩ := exists_localLogarithmicProduct_Betti_boundary
    (V := V p) (T := T p j) W U D normal π r hr (fun _ => rfl) h (fun _ => rfl) hU hf
    L a ha hHol (pivotTangentDimension p j) regular
  refine ⟨form,alpha,?_,?_⟩
  · intro x v
    refine (hEval x v).trans ?_
    apply congrArg (fun c : ℂ => c + (Algebra.SmoothManifoldForm.pullback (Subtype.val : U → W)
      (contMDiff_subtype_val (U := U)) regular.val) x v)
    change _ * wedgeCovectors ℂ (V p) (Fin.addCases
      (fun _ : Fin 1 => ContinuousLinearMap.proj j)
      (fun i : Fin 4 => (tangentFrame p j i).comp (tangentProjection p j))) _ = _
    rw [normalFirstVolume_eq]
    unfold a π normal
    rw [zeroSection_projection]
    have hκ : κ ≠ 0 := Complex.two_pi_I_ne_zero
    have hS := pivotNormalSign_mul_self p j
    let n := x.val.val j
    let hG := g (Function.update x.val.val j 0)
    let hV := pivotCoordinateVolume p (fun i => OpenEquivalence.openTangentEquiv x.val
      (mfderiv 𝓘(ℝ, V p) 𝓘(ℝ, V p) (Subtype.val : U → W) x (v i)))
    change (κ⁻¹ * n⁻¹ * (κ * pivotNormalSign p j * hG)) * (pivotNormalSign p j * hV) =
      (hG / n) * hV
    calc
      _ = (κ⁻¹ * κ) * (pivotNormalSign p j * pivotNormalSign p j) * (hG / n) * hV := by
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [inv_mul_cancel₀ hκ,hS,one_mul,one_mul]
  · exact hBetti

#print axioms exists_pivotNormal_logarithmicBettiResidue

/-- At a regular point of the actual compact cubic the native simple
pole from the pivot chart has the ordinary Betti residue given by
the closed tangential form and the normal Thom class. Evaluation of
the form uses the full variable Jacobian of the actual inverse chart. -/
theorem exists_compactPivot_simplePole_localBettiResidue
    (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0)
    (hreg : ¬ ∀ i, eval (dehomogenizedLift p u) (pderiv i (cubicAnalyticChartPolynomial A b)) = 0)
    (N : MvPolynomial (PivotIndex p) ℂ) :
    let P := pivotPolynomial A b p
    let x := pivotCoordinates p u
    ∃ (j : PivotIndex p) (e : OpenPartialHomeomorph (V p) (V p)) (W : Opens (V p)),
      let U := pivotPuncturedOpen p j W
      let h := pivotNormalMap p j W
      let hU := pivotNormalMap_mapsTo p j W
      ∃ (form : ManifoldDeRham.manifoldClosedForms (V p) U 5)
        (residue : ManifoldDeRham.manifoldClosedForms (V p) W 4),
      x ∈ e.source ∧ normalPivot P j x ∈ W ∧
      (∀ y ∈ W, eval (e.symm y) P = y j) ∧
      (∀ (y : U) (v : Fin 5 → TangentSpace 𝓘(ℝ, V p) y),
        form.val y v =
          (eval (e.symm y.val.val) N / eval (e.symm y.val.val) P) *
            (Matrix.of (fun k : PivotIndex p =>
              fderiv ℝ (e.symm : V p → V p) y.val.val
                (OpenEquivalence.openTangentEquiv y.val
                  (mfderiv 𝓘(ℝ, V p) 𝓘(ℝ, V p) (Subtype.val : U → W) y
                    (v (pivotCoordinateOrder p k)))))).det) ∧
      RelativeSequence.relativeCohomologyConnecting C (TopCat.of W) (U : Set W) 5
        (smoothClosedFormBettiClass (E := V p) (X := ↥U) 5 form) =
        RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup (R := ℂ)
          (TopCat.of W) (U : Set W) 2 4
          (rationalToComplexRelativeCohomology (TopCat.of W) (U : Set W) 2
            ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
              RelativeSequence.relativeSingularCohomologyMap Q h hU 2
                WindingResidue.Constructions.ExponentialCocycle.planeNormalClass))
          (smoothClosedFormBettiClass 4 residue) := by
  obtain ⟨j,e,W,g,k,hk,hx,hy,hW,hg,hClosed,hNormal,hVol⟩ :=
    exists_compactPivot_simplePole_residueVolume A b p u hz hreg N
  let U := pivotPuncturedOpen p j W
  let P := pivotPolynomial A b p
  let regular : ManifoldDeRham.manifoldClosedForms (V p) W 5 :=
    ⟨scalarTopForm W (pivotCoordinateVolume p) k hk,hClosed⟩
  obtain ⟨form,residue,hForm,hRel⟩ := exists_pivotNormal_logarithmicBettiResidue p j W
    (fun y hy => by simpa only [zero_smul] using hW y hy 0 ⟨le_rfl,zero_le_one⟩) g hg regular
  refine ⟨j,e,W,form,residue,hx,hy,hNormal,?_,hRel⟩
  intro y v
  let z (i : Fin 5) := OpenEquivalence.openTangentEquiv y.val
    (mfderiv 𝓘(ℝ, V p) 𝓘(ℝ, V p) (Subtype.val : U → W) y (v i))
  let vz := z ∘ pivotCoordinateOrder p
  have hI : vz ∘ (pivotCoordinateOrder p).symm = z := by funext i; simp [vz]
  have hV := pivotCoordinateVolume_apply p vz
  rw [hI] at hV
  let i := (Subtype.val : U → W)
  let hi := (contMDiff_subtype_val (I := 𝓘(ℝ, V p)) (U := U) (n := ∞))
  have hRegular : (Algebra.SmoothManifoldForm.pullback i hi regular.val) y v =
      k y.val.val * pivotCoordinateVolume p z := by
    change (Algebra.SmoothManifoldForm.pullback i hi
      (scalarTopForm W (pivotCoordinateVolume p) k hk)) y v = _
    unfold scalarTopForm
    rw [Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      OpenEquivalence.smoothOpenManifoldEquiv_apply,OpenD.SmoothOpenForm.ofRaw_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply]
    rfl
  rw [hForm,hRegular]
  change (g (Function.update y.val.val j 0) / y.val.val j) * pivotCoordinateVolume p z +
    k y.val.val * pivotCoordinateVolume p z =
    (eval (e.symm y.val.val) N / eval (e.symm y.val.val) P) *
      (Matrix.of (fun k : PivotIndex p => fderiv ℝ (e.symm : V p → V p) y.val.val (vz k))).det
  rw [hV,← add_mul]
  exact (hVol y.val.val y.val.property y.property vz).symm

#print axioms exists_compactPivot_simplePole_localBettiResidue

end
end MumfordUpstream.CubicCompactPivotChart
