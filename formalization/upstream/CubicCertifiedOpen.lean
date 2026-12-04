import MumfordUpstream.CubicCertifiedNeighborhood

/-! The successive localized coefficient charts, including the Newton
certificate, define an open subset of complex plane parameter space. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Topology Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition (CubicCoefficients)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem continuous_localized_evaluation {X R S : Type*}
    [TopologicalSpace X] [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (e : X → S →+* ℂ)
    (h : ∀ r : R, Continuous (fun x => e x (algebraMap R S r))) (s : S) :
    Continuous (fun x => e x s) := by
  obtain ⟨r,m,rfl⟩ := IsLocalization.exists_mk'_eq M s
  have hm (x : X) : e x (algebraMap R S (m : R)) ≠ 0 :=
    ((IsLocalization.map_units S m).map (e x)).ne_zero
  have he (x : X) : e x (IsLocalization.mk' S r m) =
      e x (algebraMap R S r) / e x (algebraMap R S (m : R)) := by
    apply (eq_div_iff (hm x)).mpr
    simpa only [map_mul] using congrArg (e x) (IsLocalization.mk'_spec S r m)
  simp_rw [he]
  exact (h r).div (h (m : R)) hm

private theorem continuous_row_entry (i j : Fin 4) :
    Continuous (fun q : CubicPlaneParameter => q.rows.entries i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

private def pivotStage : Set CubicPlaneParameter :=
  {q | q.rows.entries 0 2 ≠ 0 ∧ q.rows.entries 1 2 ≠ 0}

private theorem isOpen_pivotStage : IsOpen pivotStage :=
  (isOpen_ne_fun (continuous_row_entry 0 2) continuous_const).inter
    (isOpen_ne_fun (continuous_row_entry 1 2) continuous_const)

private def pivotEval (q : pivotStage) : ConfigurationChart →+* ℂ :=
  configurationEvaluation q.val.rows q.val.2 q.property.1 q.property.2

private theorem continuous_parameterEval {S ι : Type*} [TopologicalSpace S]
    (w : S → ι → ℂ) (hw : Continuous w) (p : MvPolynomial ι ℚ) :
    Continuous fun x => MvPolynomial.eval₂ (Rat.castHom ℂ) (w x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval₂_C] using
      (continuous_const : Continuous (fun _ : S => Rat.castHom ℂ c))
  | add a b ha hb =>
    exact (Continuous.add ha hb).congr (fun x => by simp only [Pi.add_apply, eval₂_add])
  | mul_X a i ha =>
    exact (Continuous.mul ha ((continuous_apply i).comp hw)).congr (fun x =>
      by simp only [Pi.mul_apply, Function.comp_apply, eval₂_mul, eval₂_X])

private theorem continuous_pivotEval (s : ConfigurationChart) : Continuous (fun q : pivotStage => pivotEval q s) := by
  apply continuous_localized_evaluation (Submonoid.powers pivotProduct) pivotEval _ s
  intro p
  let w (q : pivotStage) : PlaneParameter → ℂ :=
    Sum.elim (fun ij => q.val.rows.entries ij.1 ij.2) (fun _ => q.val.2)
  have hEq (q : pivotStage) : pivotEval q (algebraMap ConfigurationRing ConfigurationChart p) =
      eval₂Hom (Rat.castHom ℂ) (w q) p := by
    rw [pivotEval, configurationEvaluation, IsLocalization.Away.lift_eq]
    rfl
  have hw : Continuous w := continuous_pi fun i => by
    cases i with
    | inl j => exact (continuous_row_entry j.1 j.2).comp continuous_subtype_val
    | inr _ => exact continuous_snd.comp continuous_subtype_val
  exact (continuous_parameterEval w hw p).congr (fun q => (hEq q).symm)

private theorem pivotEval_a5Base (q : pivotStage) :
    pivotEval q universalCubicCoefficients.a5Base = (coefficients q.val.rows q.val.2).a5Base :=
  congrArg CubicCoefficients.a5Base (universalCubicCoefficients_specialize q.val.rows q.val.2 q.property.1 q.property.2)

private def rootStage : Set pivotStage :=
  {q | pivotEval q universalCubicCoefficients.a5Base ≠ 0}

private theorem isOpen_rootStage : IsOpen rootStage :=
  isOpen_ne_fun (continuous_pivotEval _) continuous_const

private theorem rootStage_a5Base_ne_zero (q : rootStage) :
    (coefficients q.val.val.rows q.val.val.2).a5Base ≠ 0 := by
  rw [← pivotEval_a5Base q.val]
  exact q.property

private def rootEval (q : rootStage) : SecondSectionChart →+* ℂ :=
  sectionChartEvaluation q.val.val.rows q.val.val.2 q.val.property.1 q.val.property.2 (rootStage_a5Base_ne_zero q)

private theorem continuous_rootEval (s : SecondSectionChart) : Continuous (fun q : rootStage => rootEval q s) := by
  apply continuous_localized_evaluation (Submonoid.powers universalCubicCoefficients.a5Base) rootEval _ s
  intro p
  have he (q : rootStage) : rootEval q (algebraMap ConfigurationChart SecondSectionChart p) = pivotEval q.val p :=
    sectionChartEvaluation_algebraMap q.val.val.rows q.val.val.2 q.val.property.1 q.val.property.2
      (rootStage_a5Base_ne_zero q) p
  simp_rw [he]
  exact (continuous_pivotEval p).comp continuous_subtype_val

private def frameStage : Set rootStage := {q | rootEval q sectionFrameDeterminant ≠ 0}

private theorem isOpen_frameStage : IsOpen frameStage :=
  isOpen_ne_fun (continuous_rootEval _) continuous_const

private def frameEval (q : frameStage) : FrameChart →+* ℂ :=
  frameChartEvaluation (rootEval q.val) q.property

private theorem continuous_frameEval (s : FrameChart) : Continuous (fun q : frameStage => frameEval q s) := by
  apply continuous_localized_evaluation (Submonoid.powers sectionFrameDeterminant) frameEval _ s
  intro p
  have he (q : frameStage) : frameEval q (algebraMap SecondSectionChart FrameChart p) = rootEval q.val p :=
    frameChartEvaluation_map (rootEval q.val) q.property p
  simp_rw [he]
  exact (continuous_rootEval p).comp continuous_subtype_val

private def certStage : Set frameStage := {q | frameEval q configurationNewtonFaces.certificate ≠ 0}

private theorem isOpen_certStage : IsOpen certStage :=
  isOpen_ne_fun (continuous_frameEval _) continuous_const

private def restoreParameter (q : frameStage) : CubicPlaneParameter := q.val.val.val

/-- The certified parameter conditions define an open subset of the
ordinary complex topology on all plane parameters. -/
theorem isOpen_certifiedCubicPlaneParameters : IsOpen certifiedCubicPlaneParameters := by
  have hImage : restoreParameter '' certStage = certifiedCubicPlaneParameters := by
    ext q
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨t.val.val.property.1,t.val.val.property.2,rootStage_a5Base_ne_zero t.val,t.property,?_⟩
      rw [NewtonFaceFamily.fieldPoint_mem_principalOpen, ← NewtonFaceFamily.map_certificate]
      exact ht
    · rintro ⟨h₀,h₁,hA,hdet,hOpen⟩
      let p : pivotStage := ⟨q,h₀,h₁⟩
      have ha : pivotEval p universalCubicCoefficients.a5Base ≠ 0 := by rw [pivotEval_a5Base]; exact hA
      let r : rootStage := ⟨p,ha⟩
      let t : frameStage := ⟨r,hdet⟩
      refine ⟨t,?_,rfl⟩
      rw [NewtonFaceFamily.fieldPoint_mem_principalOpen, ← NewtonFaceFamily.map_certificate] at hOpen
      exact hOpen
  rw [← hImage]
  exact (isOpen_pivotStage.isOpenMap_subtype_val.comp
    (isOpen_rootStage.isOpenMap_subtype_val.comp isOpen_frameStage.isOpenMap_subtype_val)) _ isOpen_certStage

#print axioms isOpen_certifiedCubicPlaneParameters

end

end MumfordUpstream.CubicAmbientTopology
