import MumfordUpstream.CubicChartTopCoefficient

/-! # Transition law for numerators of the actual pole forms -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev chartTransition (a b : AmbientChartIndex) : OpenPartialHomeomorph AmbientModel AmbientModel :=
  (ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)

def transitionOpen (a b : AmbientChartIndex) : Opens AmbientModel :=
  ⟨(chartTransition a b).source, (chartTransition a b).open_source⟩

private abbrev chartWhole (a : AmbientChartIndex) := chartPreimageOpen a ⊤

/-- The transition into the full affine coordinates of the second chart. -/
def transitionOnOpen (a b : AmbientChartIndex) : transitionOpen a b → chartWhole b := fun x =>
  ⟨chartTransition a b x.val, trivial⟩

private theorem holomorphicOnOpen {V : Opens AmbientModel} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : AmbientModel → F}
    (h : ContDiffOn ℂ ∞ f V) : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, F) ∞ (fun x : V => f x.val) := by
  intro x
  have hf := (h x.val x.property).contDiffAt (V.isOpen.mem_nhds x.property)
  exact hf.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt

theorem transitionOnOpen_contMDiff (a b : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (transitionOnOpen a b) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact holomorphicOnOpen (V := transitionOpen a b) (f := chartTransition a b)
    (ambientAnalyticChart_transition_contDiffOn a b ∞)

private def transitionOnComplement (a b : AmbientChartIndex) :
    (↥(transitionOpen a b ⊓ affineComplement a)) → ↥(chartWhole b ⊓ affineComplement b) := fun x =>
  ⟨chartTransition a b x.val, trivial, by
    change ambientDefiningFunction b (chartTransition a b x.val) ≠ 0
    rw [ambientDefiningFunction_eq_mul_factor a b x.val x.property.1]
    exact mul_ne_zero (ambientDefiningFactor_ne_zero a b x.val x.property.1) x.property.2⟩

private theorem transitionOnComplement_contMDiff (a b : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (transitionOnComplement a b) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact holomorphicOnOpen ((ambientAnalyticChart_transition_contDiffOn a b ∞).mono inf_le_left)

def transitionFactorOnOpen (a b : AmbientChartIndex) :
    C^∞⟮𝓘(ℂ, AmbientModel), transitionOpen a b; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun x => ambientDefiningFactor a b x.val, holomorphicOnOpen (ambientDefiningFactor_contDiffOn a b ∞)⟩

private theorem chartTransition_parametrization (a b : AmbientChartIndex) (x : transitionOpen a b) :
    ambientChartParametrization b (chartTransition a b x.val) = ambientChartParametrization a x.val := by
  have hx := x.property
  change x.val ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source at hx
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, ambientAnalyticChart_symm_apply] at hx
  rw [OpenPartialHomeomorph.trans_apply, ambientAnalyticChart_symm_apply, ← ambientAnalyticChart_symm_apply b]
  exact (ambientAnalyticChart b).left_inv hx.2

/-- A form on the global complement gives the same holomorphic form under
the transition between the two chart pullbacks. -/
theorem ambientPoleChartPullback_onOverlap (a b : AmbientChartIndex) (p : ℕ)
    (form : HolomorphicFormsOnAmbientComplementOpen ⊤ p) :
    ambientPoleChartPullback a p ⊤ (transitionOpen a b) (fun _ _ => trivial) form =
      Holomorphic.HolomorphicPullback.pullback (transitionOnComplement a b)
        (transitionOnComplement_contMDiff a b) p
          (ambientPoleChartPullback b p ⊤ (chartWhole b) le_rfl form) := by
  unfold ambientPoleChartPullback
  rw [← Holomorphic.HolomorphicPullback.pullback_comp]
  have he : (chartParametrizationOnComplement a ⊤ (transitionOpen a b) (fun _ _ => trivial)) =
      (chartParametrizationOnComplement b ⊤ (chartWhole b) le_rfl) ∘ transitionOnComplement a b := by
    funext x
    exact Subtype.ext (chartTransition_parametrization a b ⟨x.val, x.property.1⟩).symm
  have same (f g : (↥(transitionOpen a b ⊓ affineComplement a)) → ↥((⊤ : Opens CompactAmbient) ⊓ ambientComplement))
      (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
      (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g) (h : f = g) :
      Holomorphic.HolomorphicPullback.pullback f hf p form = Holomorphic.HolomorphicPullback.pullback g hg p form := by
    subst g
    rfl
  exact same _ _ _ _ he

theorem affinePoleOnOpen_function_smul (a : AmbientChartIndex) (p k : ℕ) (U : Opens AmbientModel)
    (f : C^∞⟮𝓘(ℂ, AmbientModel), U; 𝓘(ℂ), ℂ⟯)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel U p) :
    affinePoleOnOpen a p k U (f • η) =
      (f.comp ⟨Opens.inclusion (show U ⊓ affineComplement a ≤ U from inf_le_left),
        contMDiff_inclusion inf_le_left⟩) • affinePoleOnOpen a p k U η := by
  let j : (↥(U ⊓ affineComplement a)) → U := Opens.inclusion inf_le_left
  let hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j := contMDiff_inclusion _
  change (reciprocalOnIntersection a U ^ k) • Holomorphic.HolomorphicPullback.pullback j hj p (f • η) =
    f.comp ⟨j, hj⟩ • ((reciprocalOnIntersection a U ^ k) • Holomorphic.HolomorphicPullback.pullback j hj p η)
  rw [ManifoldHolomorphicModules.pullback_function_smul, smul_smul, smul_smul, mul_comm]

set_option maxHeartbeats 1500000 in
theorem affinePoleOnOpen_pullback_of_factor (a b : AmbientChartIndex) (p k : ℕ)
    {U V : Opens AmbientModel} (g : U → V) (g' : (↥(U ⊓ affineComplement a)) → ↥(V ⊓ affineComplement b))
    (hg : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g)
    (hg' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ g')
    (hcomp : (Opens.inclusion inf_le_left : (↥(V ⊓ affineComplement b)) → V) ∘ g' =
      g ∘ (Opens.inclusion inf_le_left : (↥(U ⊓ affineComplement a)) → U))
    (u : C^∞⟮𝓘(ℂ, AmbientModel), U; 𝓘(ℂ), ℂ⟯) (hu : ∀ x, u x ≠ 0)
    (he : ∀ x : U, ambientDefiningFunction b (g x).val = u x * ambientDefiningFunction a x.val)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel V p) :
    affinePoleOnOpen a p k U (Holomorphic.HolomorphicPullback.pullback g hg p η) =
      ((u ^ k).comp ⟨Opens.inclusion (show U ⊓ affineComplement a ≤ U from inf_le_left),
        contMDiff_inclusion inf_le_left⟩) • Holomorphic.HolomorphicPullback.pullback g' hg' p (affinePoleOnOpen b p k V η) := by
  let j : (↥(U ⊓ affineComplement a)) → U := Opens.inclusion inf_le_left
  let j' : (↥(V ⊓ affineComplement b)) → V := Opens.inclusion inf_le_left
  let hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j := contMDiff_inclusion _
  let hj' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j' := contMDiff_inclusion _
  let ra := reciprocalOnIntersection a U ^ k
  let rb := reciprocalOnIntersection b V ^ k
  let f := (u ^ k).comp ⟨j, hj⟩
  have hf : ra = f * rb.comp ⟨g', hg'⟩ := by
    apply ContMDiffMap.ext
    intro x
    change (ambientDefiningFunction a x.val)⁻¹ ^ k = (u (j x)) ^ k *
      (ambientDefiningFunction b (g' x).val)⁻¹ ^ k
    have h := congrArg Subtype.val (congrFun hcomp x)
    change (g' x).val = (g (j x)).val at h
    rw [h, he, ← mul_pow]
    apply congrArg (fun t : ℂ => t ^ k)
    have hc := hu (j x)
    have ha : ambientDefiningFunction a x.val ≠ 0 := x.property.2
    change (ambientDefiningFunction a x.val)⁻¹ = u (j x) * (u (j x) * ambientDefiningFunction a x.val)⁻¹
    field_simp
  change ra • Holomorphic.HolomorphicPullback.pullback j hj p
      (Holomorphic.HolomorphicPullback.pullback g hg p η) =
    f • Holomorphic.HolomorphicPullback.pullback g' hg' p
      (rb • Holomorphic.HolomorphicPullback.pullback j' hj' p η)
  rw [ManifoldHolomorphicModules.pullback_function_smul, smul_smul, hf,
    ← Holomorphic.HolomorphicPullback.pullback_comp, ← Holomorphic.HolomorphicPullback.pullback_comp]
  have c (f f' : (↥(U ⊓ affineComplement a)) → V)
      (hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f)
      (hf' : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f') (h : f = f') :
      Holomorphic.HolomorphicPullback.pullback f hf p η = Holomorphic.HolomorphicPullback.pullback f' hf' p η := by
    subst f'
    rfl
  exact congrArg (fun h => (f * rb.comp ⟨g', hg'⟩) • h) (c _ _ _ _ hcomp.symm)

set_option maxHeartbeats 1500000 in
private theorem affinePoleOnOpen_pullback_transition (a b : AmbientChartIndex) (p k : ℕ)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel (chartWhole b) p) :
    affinePoleOnOpen a p k (transitionOpen a b)
      (Holomorphic.HolomorphicPullback.pullback (transitionOnOpen a b) (transitionOnOpen_contMDiff a b) p η) =
      ((transitionFactorOnOpen a b ^ k).comp
        ⟨Opens.inclusion (show transitionOpen a b ⊓ affineComplement a ≤ transitionOpen a b from inf_le_left),
          contMDiff_inclusion inf_le_left⟩) •
        Holomorphic.HolomorphicPullback.pullback (transitionOnComplement a b)
          (transitionOnComplement_contMDiff a b) p (affinePoleOnOpen b p k (chartWhole b) η) :=
  affinePoleOnOpen_pullback_of_factor a b p k (transitionOnOpen a b) (transitionOnComplement a b)
    (transitionOnOpen_contMDiff a b) (transitionOnComplement_contMDiff a b) rfl (transitionFactorOnOpen a b)
    (fun x => ambientDefiningFactor_ne_zero a b x.val x.property)
    (fun x => ambientDefiningFunction_eq_mul_factor a b x.val x.property) η

set_option maxHeartbeats 1800000 in
/-- Cleared numerators of a global pole form transform by the indicated
power of the actual defining factor on every affine chart overlap. -/
theorem globalChartNumerator_overlap (a b : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms p k S) :
    Holomorphic.HolomorphicPullback.pullback (transitionOnOpen a b) (transitionOnOpen_contMDiff a b) p
      (globalChartNumerator b p k S form).val = (transitionFactorOnOpen a b ^ k) •
        holomorphicOpenRestriction (V := chartWhole a) (U := transitionOpen a b) (fun _ _ => trivial) p
          (globalChartNumerator a p k S form).val := by
  let U := transitionOpen a b
  let V := chartWhole a
  let h : U ≤ V := fun _ _ => trivial
  let η := (globalChartNumerator a p k S form).val
  let ξ := (globalChartNumerator b p k S form).val
  have hA : ambientPoleChartPullback a p ⊤ U h form.val = affinePoleOnOpen a p k U (holomorphicOpenRestriction h p η) := by
    rw [ambientPoleChartPullback_restrictChart a p ⊤ h (le_refl V), globalChartNumerator_fraction a p k S form,
      affinePoleOnOpen_natural a p k h]
  have hB := ambientPoleChartPullback_onOverlap a b p form.val
  rw [globalChartNumerator_fraction b p k S form] at hB
  apply affinePoleOnOpen_injective a p k U
  rw [affinePoleOnOpen_pullback_transition, affinePoleOnOpen_function_smul]
  exact congrArg (fun t : Holomorphic.DeRhamComplex.forms AmbientModel (↥(U ⊓ affineComplement a)) p =>
    ((transitionFactorOnOpen a b ^ k).comp
      ⟨Opens.inclusion (show U ⊓ affineComplement a ≤ U from inf_le_left), contMDiff_inclusion inf_le_left⟩) • t)
    (hB.symm.trans hA)

#print axioms ambientPoleChartPullback_onOverlap
#print axioms globalChartNumerator_overlap

end

end MumfordUpstream.CubicAmbientTopology
