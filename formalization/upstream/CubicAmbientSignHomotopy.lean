import MumfordUpstream.CubicAmbientTopology
import MumfordUpstream.CubicRelativePurity
import OAI.AlgebraicTopology.Cohomology.Singular.Homotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The deck sign is isotopic to the identity on the ambient projective bundle -/

namespace MumfordUpstream.CubicAmbientSignHomotopy

open CategoryTheory TopologicalSpace Topology Set
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev CStar := {s : ℂ // s ≠ 0}

private def fibreRotation (s : ℂ) (v : Fibre) : Fibre := ![v 0, v 1, v 2, v 3, s * v 4]

private def fibreRotationLinear (s : ℂ) : Fibre →ₗ[ℂ] Fibre where
  toFun := fibreRotation s
  map_add' v w := by funext j; fin_cases j <;> simp [fibreRotation, mul_add]
  map_smul' a v := by funext j; fin_cases j <;> simp [fibreRotation, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem fibreRotationLinear_apply (s : ℂ) (v : Fibre) : fibreRotationLinear s v = fibreRotation s v := rfl

private theorem fibreRotationLinear_injective (s : CStar) : Function.Injective (fibreRotationLinear s.val) := by
  intro v w h
  funext j
  have hj := congrFun h j
  change fibreRotation s.val v j = fibreRotation s.val w j at hj
  fin_cases j <;> simp [fibreRotation] at hj ⊢
  all_goals first | exact hj | exact hj.resolve_right s.property

private def projectiveRotation (s : CStar) : ProjectiveFibre → ProjectiveFibre :=
  Projectivization.map (fibreRotationLinear s.val) (fibreRotationLinear_injective s)

private theorem continuous_projectiveRotation : Continuous (fun p : CStar × ProjectiveFibre => projectiveRotation p.1 p.2) := by
  let q : FibreNonzero → ProjectiveFibre := Projectivization.mk' ℂ
  have hq : IsOpenQuotientMap (Prod.map (id : CStar → CStar) q) :=
    IsOpenQuotientMap.id.prodMap ProjectiveZeroLocus.isOpenQuotientMap_projectivization_mk'
  apply hq.isQuotientMap.continuous_iff.mpr
  let g (p : CStar × FibreNonzero) : Fibre := fibreRotation p.1.val p.2.val
  have hg : Continuous g := by
    have cv (j : Fin 5) : Continuous (fun p : CStar × FibreNonzero => p.2.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    have cs : Continuous (fun p : CStar × FibreNonzero => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have c4 : Continuous (fun p : CStar × FibreNonzero => p.1.val * p.2.val 4) := cs.mul (cv 4)
    apply continuous_pi
    intro j
    fin_cases j
    all_goals first | simpa [g, fibreRotation] using cv _ | simpa [g, fibreRotation] using c4
  have hne (p : CStar × FibreNonzero) : g p ≠ 0 := by
    intro h
    apply p.2.property
    apply fibreRotationLinear_injective p.1
    exact h.trans ((fibreRotationLinear p.1.val).map_zero).symm
  exact (ProjectiveCompactness.continuous_projectivization_mk' ℂ Fibre).comp (hg.subtype_mk hne)

private theorem projectiveRotation_one (p : ProjectiveFibre) : projectiveRotation ⟨1, one_ne_zero⟩ p = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [projectiveRotation, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    change (1 : ℂ) • v = fibreRotation 1 v
    rw [one_smul]
    funext j
    fin_cases j <;> simp [fibreRotation]

private theorem projectiveRotation_negOne (p : ProjectiveFibre) :
    projectiveRotation ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ p = projectiveSign p := by
  induction p using Projectivization.ind with
  | h v hv =>
    let w : FibreNonzero := ⟨fibreRotation (-1) v, by
      intro hz
      exact hv (fibreRotationLinear_injective ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
        (hz.trans ((fibreRotationLinear (-1)).map_zero).symm))⟩
    have hEq := projectiveSign_mk_eq (v := ⟨v, hv⟩) w 1 (by
      rw [one_smul]
      funext j
      fin_cases j <;> simp [w, fibreRotation, signVector])
    rw [projectiveRotation, Projectivization.map_mk]
    exact hEq.symm

private theorem projectiveRotation_overlap (s : CStar) (p : OverlapAmbient) :
    (overlapTransition (p.1, projectiveRotation s p.2)).2 = projectiveRotation s (overlapTransition p).2 := by
  rcases p with ⟨h, p⟩
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [overlapTransition, projectiveRotation, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    change (1 : ℂ) • fibreRotation s.val (fibreChange h.val v) = fibreChange h.val (fibreRotation s.val v)
    rw [one_smul]
    funext j
    fin_cases j <;> simp [fibreChange, fibreRotation, mul_div_assoc]

private def rotateChart (s : CStar) (p : Ambient) : Ambient := (p.1, projectiveRotation s p.2)

private theorem rotateChart_glued (s : CStar) {p q : Ambient} (h : finiteAmbientInclusion p = infinityAmbientInclusion q) :
    finiteAmbientInclusion (rotateChart s p) = infinityAmbientInclusion (rotateChart s q) := by
  obtain ⟨r, hr, hr'⟩ := ambientOverlap_of_eq h
  let v : OverlapAmbient := (r.1, projectiveRotation s r.2)
  have h₁ : finiteAmbientInclusion (rotateChart s p) = (ambientOverlapChart v : ambientTop) := by
    rw [← hr, ambientOverlapChart_finite]
    rfl
  have h₂ : (ambientOverlapChart v : ambientTop) = infinityAmbientInclusion (rotateChart s q) := by
    rw [← hr', ambientOverlapChart_infinity]
    exact congrArg infinityAmbientInclusion (Prod.ext rfl (projectiveRotation_overlap s r))
  exact h₁.trans h₂

private def ambientRotation (s : CStar) : CompactAmbient → CompactAmbient :=
  Quotient.lift (Sum.elim (finiteAmbientInclusion ∘ rotateChart s) (infinityAmbientInclusion ∘ rotateChart s)) (by
    rintro (p | p) (q | q) h
    · change p = q at h; rw [h]
    · exact rotateChart_glued s (Quotient.sound h)
    · exact (rotateChart_glued s ((Quotient.sound h).symm)).symm
    · change p = q at h; rw [h])

private theorem ambientRotation_finite (s : CStar) (a : Ambient) :
    ambientRotation s (finiteAmbientInclusion a) = finiteAmbientInclusion (rotateChart s a) := rfl

private theorem ambientRotation_infinity (s : CStar) (a : Ambient) :
    ambientRotation s (infinityAmbientInclusion a) = infinityAmbientInclusion (rotateChart s a) := rfl

private theorem continuous_ambientRotation : Continuous (fun p : CStar × CompactAmbient => ambientRotation p.1 p.2) := by
  let f (p : CStar × Ambient) := (p.1, finiteAmbientInclusion p.2)
  let g (p : CStar × Ambient) := (p.1, infinityAmbientInclusion p.2)
  let q : (CStar × Ambient) ⊕ (CStar × Ambient) → CStar × CompactAmbient := Sum.elim f g
  have hf : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap finiteAmbientInclusion_isOpenEmbedding
  have hg : IsOpenEmbedding g := IsOpenEmbedding.id.prodMap infinityAmbientInclusion_isOpenEmbedding
  have hq : IsOpenQuotientMap q := by
    refine ⟨?_, hf.continuous.sumElim hg.continuous, ?_⟩
    · rintro ⟨s, a⟩
      induction a using Quotient.inductionOn with
      | _ a => rcases a with p | p
               · exact ⟨.inl (s, p), rfl⟩
               · exact ⟨.inr (s, p), rfl⟩
    · exact hf.isOpenMap.sumElim hg.isOpenMap
  apply hq.isQuotientMap.continuous_iff.mpr
  let F (p : CStar × Ambient) : CStar × ProjectiveFibre := (p.1, p.2.2)
  let R (p : CStar × ProjectiveFibre) : ProjectiveFibre := projectiveRotation p.1 p.2
  have hFibre : Continuous F :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hBase : Continuous (fun p : CStar × Ambient => p.2.1) := continuous_fst.comp continuous_snd
  have hRot : Continuous (R ∘ F) := Continuous.comp (g := R) (f := F) continuous_projectiveRotation hFibre
  have hr : Continuous (fun p : CStar × Ambient => rotateChart p.1 p.2) := hBase.prodMk hRot
  have hq' : (fun p : CStar × CompactAmbient => ambientRotation p.1 p.2) ∘ q =
      Sum.elim (finiteAmbientInclusion ∘ fun p : CStar × Ambient => rotateChart p.1 p.2)
        (infinityAmbientInclusion ∘ fun p : CStar × Ambient => rotateChart p.1 p.2) := by
    funext z
    rcases z with p | p
    · simp only [Function.comp_apply, q, Sum.elim_inl, f, ambientRotation_finite]
    · simp only [Function.comp_apply, q, Sum.elim_inr, g, ambientRotation_infinity]
  rw [hq']
  exact (continuous_finiteAmbientInclusion.comp hr).sumElim (continuous_infinityAmbientInclusion.comp hr)

private theorem ambientRotation_one (p : CompactAmbient) : ambientRotation ⟨1, one_ne_zero⟩ p = p := by
  induction p using Quotient.inductionOn with
  | _ a =>
    rcases a with a | a
    · exact congrArg finiteAmbientInclusion (Prod.ext rfl (projectiveRotation_one a.2))
    · exact congrArg infinityAmbientInclusion (Prod.ext rfl (projectiveRotation_one a.2))

private theorem projectiveRotation_mul (s t : CStar) (p : ProjectiveFibre) :
    projectiveRotation s (projectiveRotation t p) = projectiveRotation ⟨s.val * t.val, mul_ne_zero s.property t.property⟩ p := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [projectiveRotation, Projectivization.map_mk]
    have h : fibreRotation s.val (fibreRotation t.val v) = fibreRotation (s.val * t.val) v := by
      funext j
      fin_cases j <;> simp [fibreRotation, mul_assoc]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    rw [one_smul, fibreRotationLinear_apply, fibreRotationLinear_apply, fibreRotationLinear_apply]
    exact h.symm

private theorem ambientRotation_mul (s t : CStar) (p : CompactAmbient) :
    ambientRotation s (ambientRotation t p) = ambientRotation ⟨s.val * t.val, mul_ne_zero s.property t.property⟩ p := by
  induction p using Quotient.inductionOn with
  | _ a =>
    rcases a with a | a
    · exact congrArg finiteAmbientInclusion (Prod.ext rfl (projectiveRotation_mul s t a.2))
    · exact congrArg infinityAmbientInclusion (Prod.ext rfl (projectiveRotation_mul s t a.2))

private theorem continuous_ambientRotation_fixed (s : CStar) : Continuous (ambientRotation s) := by
  let p : CompactAmbient → CStar × CompactAmbient := fun x => (s,x)
  have hp : Continuous p := continuous_const.prodMk continuous_id
  let g : CStar × CompactAmbient → CompactAmbient := fun x => ambientRotation x.1 x.2
  have hg : Continuous g := continuous_ambientRotation
  change Continuous (g ∘ p)
  exact Continuous.comp (g := g) (f := p) hg hp

/-- Nonzero scaling of the covering coordinate is an actual homeomorphism
of the compact projective bundle, defined on both bundle charts. -/
def ambientCoveringScale (s : ℂˣ) : CompactAmbient ≃ₜ CompactAmbient where
  toFun := ambientRotation ⟨s.val,s.ne_zero⟩
  invFun := ambientRotation ⟨(s⁻¹).val,(s⁻¹).ne_zero⟩
  left_inv x := (ambientRotation_mul _ _ x).trans (by
    have h : (⟨(s⁻¹).val * s.val, mul_ne_zero (s⁻¹).ne_zero s.ne_zero⟩ : CStar) = ⟨1,one_ne_zero⟩ :=
      Subtype.ext (by simp)
    rw [h, ambientRotation_one])
  right_inv x := (ambientRotation_mul _ _ x).trans (by
    have h : (⟨s.val * (s⁻¹).val, mul_ne_zero s.ne_zero (s⁻¹).ne_zero⟩ : CStar) = ⟨1,one_ne_zero⟩ :=
      Subtype.ext (by simp)
    rw [h, ambientRotation_one])
  continuous_toFun := continuous_ambientRotation_fixed _
  continuous_invFun := continuous_ambientRotation_fixed _

def coveringScaledFibre (s : ℂˣ) (v : FibreNonzero) : FibreNonzero :=
   ⟨fibreRotation s.val v.val,
     fun hv => v.property (fibreRotationLinear_injective ⟨s.val,s.ne_zero⟩ (hv.trans ((fibreRotationLinear s.val).map_zero).symm))⟩

theorem coveringScaledFibre_val (s : ℂˣ) (v : FibreNonzero) :
    (coveringScaledFibre s v).val = ![v.val 0,v.val 1,v.val 2,v.val 3,s.val * v.val 4] := rfl

theorem ambientCoveringScale_chart (s : ℂˣ) (b : Bool) (h : ℂ) (v : FibreNonzero) :
    ambientCoveringScale s (chartInclusion b (h,Projectivization.mk' ℂ v)) =
      chartInclusion b (h,Projectivization.mk' ℂ (coveringScaledFibre s v)) := by
  have hm : projectiveRotation ⟨s.val,s.ne_zero⟩ (Projectivization.mk' ℂ v) =
      Projectivization.mk' ℂ (coveringScaledFibre s v) := by
    change Projectivization.map (fibreRotationLinear s.val) (fibreRotationLinear_injective ⟨s.val,s.ne_zero⟩)
      (Projectivization.mk ℂ v.val v.property) = _
    rw [Projectivization.map_mk]
    rfl
  cases b
  · exact congrArg finiteAmbientInclusion (congrArg (fun w : ProjectiveFibre => (h,w)) hm)
  · exact congrArg infinityAmbientInclusion (congrArg (fun w : ProjectiveFibre => (h,w)) hm)

private theorem ambientRotation_negOne (p : CompactAmbient) :
    ambientRotation ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ p = ambientSignHomeomorphism p := by
  induction p using Quotient.inductionOn with
  | _ a =>
    rcases a with a | a
    · exact congrArg finiteAmbientInclusion (Prod.ext rfl (projectiveRotation_negOne a.2))
    · exact congrArg infinityAmbientInclusion (Prod.ext rfl (projectiveRotation_negOne a.2))

/-- Scaling the covering coordinate commutes with the covering sign. -/
theorem ambientCoveringScale_commutes_sign (s : ℂˣ) (x : CompactAmbient) :
    ambientCoveringScale s (ambientSignHomeomorphism x) = ambientSignHomeomorphism (ambientCoveringScale s x) := by
  let u : CStar := ⟨s.val,s.ne_zero⟩
  let v : CStar := ⟨-1,neg_ne_zero.mpr one_ne_zero⟩
  change ambientRotation u (ambientSignHomeomorphism x) = ambientSignHomeomorphism (ambientRotation u x)
  rw [← ambientRotation_negOne x, ← ambientRotation_negOne (ambientRotation u x)]
  rw [ambientRotation_mul u v, ambientRotation_mul v u]
  exact congrArg (ambientRotation · x) (Subtype.ext (mul_comm u.val v.val))

private def halfRotation (t : unitInterval) : CStar :=
  ⟨Complex.exp ((t.val : ℂ) * Real.pi * Complex.I), Complex.exp_ne_zero _⟩

private theorem continuous_halfRotation : Continuous halfRotation := by
  apply Continuous.subtype_mk
  exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).mul continuous_const)

/-- Rotation in the covering-coordinate summand gives a homotopy of the
ambient projective bundle from the identity to the deck sign. -/
def ambientDeckSignHomotopy : TopCat.Homotopy (𝟙 ambientTop)
    (TopCat.isoOfHomeo (X := ambientTop) (Y := ambientTop) ambientSignHomeomorphism).hom where
  toFun p := ambientRotation (halfRotation p.1) p.2
  continuous_toFun := by
    change Continuous (fun p : unitInterval × CompactAmbient => ambientRotation (halfRotation p.1) p.2)
    let f (p : unitInterval × CompactAmbient) : CStar × CompactAmbient := (halfRotation p.1, p.2)
    let g (p : CStar × CompactAmbient) : CompactAmbient := ambientRotation p.1 p.2
    have h : Continuous f :=
      (continuous_halfRotation.comp continuous_fst).prodMk continuous_snd
    exact Continuous.comp (g := g) (f := f) continuous_ambientRotation h
  map_zero_left p := by
    change ambientRotation (halfRotation 0) p = p
    have h : halfRotation 0 = ⟨1, one_ne_zero⟩ := Subtype.ext (by simp [halfRotation])
    exact (congrArg (fun s => ambientRotation s p) h).trans (ambientRotation_one p)
  map_one_left p := by
    change ambientRotation (halfRotation 1) p = ambientSignHomeomorphism p
    have h : halfRotation 1 = ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ := Subtype.ext (by simp [halfRotation, Complex.exp_pi_mul_I])
    exact (congrArg (fun s => ambientRotation s p) h).trans (ambientRotation_negOne p)

/-- The ambient deck sign acts trivially on the actual rational singular cohomology in every degree. -/
theorem ambientDeckSign_singularCohomology_eq (n : ℕ) :
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (TopCat.isoOfHomeo (X := ambientTop) (Y := ambientTop) ambientSignHomeomorphism).hom n =
      Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (𝟙 ambientTop) n :=
  (Homotopy.singularCohomologyPullback_eq (ModuleCat.of ℚ ℚ) ambientDeckSignHomotopy n).symm

#print axioms ambientDeckSignHomotopy
#print axioms ambientDeckSign_singularCohomology_eq

end

end MumfordUpstream.CubicAmbientSignHomotopy
