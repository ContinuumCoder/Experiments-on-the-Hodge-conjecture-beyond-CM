import Mumford.CubicProjectiveCharts
import Mumford.CubicAffineTopology
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveCoordinateChanges
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveCharts

/-!
# The analytic projective charts of the witness cubic

The two charts are closed hypersurfaces of `ℂ × ℙ⁴(ℂ)`, for the
ordinary projective quotient topology. Their overlap is the homeomorphism
given by the manuscript's simultaneous inversion of the base and diagonal
change of homogeneous fibre coordinates.
-/

namespace MumfordUpstream.CubicProjectiveTopology

open Mumford.Cubic Set Topology CategoryTheory TopologicalSpace MvPolynomial
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates

noncomputable section

abbrev Fibre := Fin 5 → ℂ
abbrev FibreNonzero := {v : Fibre // v ≠ 0}
abbrev ProjectiveFibre := Projectivization ℂ Fibre
abbrev Ambient := ℂ × ProjectiveFibre
abbrev NonzeroBase := {h : ℂ // h ≠ 0}
abbrev OverlapAmbient := NonzeroBase × ProjectiveFibre

private abbrev project : FibreNonzero → ProjectiveFibre := Projectivization.mk' ℂ

private def chartQuotient : ℂ × FibreNonzero → Ambient := Prod.map id project

private theorem chartQuotient_open : IsOpenQuotientMap chartQuotient :=
  IsOpenQuotientMap.id.prodMap ProjectiveZeroLocus.isOpenQuotientMap_projectivization_mk'

/-- Common construction of a projective chart equation from its homogeneous lift. -/
private def projectiveLocus (equation : ℂ → Fibre → ℂ) : Set Ambient :=
  chartQuotient '' {p : ℂ × FibreNonzero | equation p.1 p.2.val = 0}

private theorem mem_projectiveLocus_mk (equation : ℂ → Fibre → ℂ)
    (hscale : ∀ (h u : ℂ) (v : Fibre), equation h (u • v) = u ^ 3 * equation h v)
    (h : ℂ) (v : FibreNonzero) : (h, project v) ∈ projectiveLocus equation ↔ equation h v.val = 0 := by
  constructor
  · rintro ⟨p, hp, he⟩
    have hh : p.1 = h := congrArg Prod.fst he
    have hline : project p.2 = project v := congrArg Prod.snd he
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ p.2.property v.property).mp hline
    change equation p.1 p.2.val = 0 at hp
    rw [hh, ← hu] at hp
    change equation h ((u : ℂ) • v.val) = 0 at hp
    rw [hscale, mul_eq_zero] at hp
    exact hp.resolve_left (pow_ne_zero _ u.ne_zero)
  · intro hzero
    exact ⟨(h, v), hzero, rfl⟩

private theorem isClosed_projectiveLocus (equation : ℂ → Fibre → ℂ)
    (hscale : ∀ (h u : ℂ) (v : Fibre), equation h (u • v) = u ^ 3 * equation h v)
    (hc : Continuous (fun p : ℂ × Fibre => equation p.1 p.2)) : IsClosed (projectiveLocus equation) := by
  apply chartQuotient_open.isQuotientMap.isCoinducing.isClosed_preimage.mp
  have he : chartQuotient ⁻¹' projectiveLocus equation =
      {p : ℂ × FibreNonzero | equation p.1 p.2.val = 0} := by
    ext p
    exact mem_projectiveLocus_mk equation hscale p.1 p.2
  rw [he]
  exact isClosed_eq (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    continuous_const

def finiteEquation (h : ℂ) (v : Fibre) : ℂ := scaledCubicEquation h (v 0) (v 1) (v 2) (v 3) (v 4)

def infinityEquation (k : ℂ) (v : Fibre) : ℂ := scaledCubicInfinity k (v 0) (v 1) (v 2) (v 3) (v 4)

theorem finiteEquation_scaling (h u : ℂ) (v : Fibre) :
    finiteEquation h (u • v) = u ^ 3 * finiteEquation h v := by
  simp [finiteEquation, scaledCubicEquation, Pi.smul_apply, smul_eq_mul]
  ring

theorem infinityEquation_scaling (k u : ℂ) (v : Fibre) :
    infinityEquation k (u • v) = u ^ 3 * infinityEquation k v := by
  simp [infinityEquation, scaledCubicInfinity, Pi.smul_apply, smul_eq_mul]
  ring

def finiteProjectiveLocus : Set Ambient := projectiveLocus finiteEquation

def infinityProjectiveLocus : Set Ambient := projectiveLocus infinityEquation

theorem finiteProjectiveLocus_mk (h : ℂ) (v : FibreNonzero) :
    (h, project v) ∈ finiteProjectiveLocus ↔ finiteEquation h v.val = 0 :=
  mem_projectiveLocus_mk _ finiteEquation_scaling h v

theorem infinityProjectiveLocus_mk (k : ℂ) (v : FibreNonzero) :
    (k, project v) ∈ infinityProjectiveLocus ↔ infinityEquation k v.val = 0 :=
  mem_projectiveLocus_mk _ infinityEquation_scaling k v

theorem isClosed_finiteProjectiveLocus : IsClosed finiteProjectiveLocus := by
  apply isClosed_projectiveLocus _ finiteEquation_scaling
  unfold finiteEquation scaledCubicEquation
  fun_prop

theorem isClosed_infinityProjectiveLocus : IsClosed infinityProjectiveLocus := by
  apply isClosed_projectiveLocus _ infinityEquation_scaling
  unfold infinityEquation scaledCubicInfinity
  fun_prop

abbrev FinitePatchAmbient := ℂ × {p : ProjectiveFibre // InPatch (0 : Fin 5) p}

abbrev NormalizedFiniteAmbient := ℂ × ({j : Fin 5 // j ≠ 0} → ℂ)

private def normalizedFibre (c : {j : Fin 5 // j ≠ 0} → ℂ) : Fibre :=
  ((dropNormalizedCoordinate (K := ℂ) (0 : Fin 5)).symm c).val

private theorem normalizedFibre_at_e (c : {j : Fin 5 // j ≠ 0} → ℂ) : normalizedFibre c 0 = 1 :=
  ((dropNormalizedCoordinate (K := ℂ) (0 : Fin 5)).symm c).property

abbrev FiniteProjectivePatch := {p : FinitePatchAmbient // (p.1, p.2.val) ∈ finiteProjectiveLocus}

abbrev NormalizedFiniteChart := {p : NormalizedFiniteAmbient // finiteEquation p.1 (normalizedFibre p.2) = 0}

private def normalizeAmbient : NormalizedFiniteAmbient ≃ₜ FinitePatchAmbient :=
  (Homeomorph.refl ℂ).prodCongr (ProjectiveCharts.projectiveAffineChart (0 : Fin 5)).symm

/-- On the open patch `e ≠ 0`, the projective equation becomes the chart
equation with the representative normalized by `e = 1`. -/
def normalizedFiniteChartHomeomorphism : NormalizedFiniteChart ≃ₜ FiniteProjectivePatch :=
  normalizeAmbient.subtype fun p => by
    have hn : normalizedFibre p.2 ≠ 0 := by
      intro he
      have hzero := congrFun he 0
      simp [normalizedFibre_at_e] at hzero
    exact (finiteProjectiveLocus_mk p.1 ⟨normalizedFibre p.2, hn⟩).symm

/-- Homogeneous fibre coordinates under inversion of the base parameter. -/
def fibreChange (h : ℂ) (v : Fibre) : Fibre := ![h * v 0, v 1, v 2, h * v 3, v 4 / h]

theorem fibreChange_inv (h : ℂ) (hh : h ≠ 0) (v : Fibre) :
    fibreChange h⁻¹ (fibreChange h v) = v := by
  funext j
  fin_cases j <;> simp [fibreChange, div_eq_mul_inv, hh]

private def fibreChangeLinear (h : ℂ) : Fibre →ₗ[ℂ] Fibre where
  toFun := fibreChange h
  map_add' v w := by
    funext j
    fin_cases j <;> simp [fibreChange, mul_add, add_div]
  map_smul' u v := by
    funext j
    fin_cases j <;> simp [fibreChange, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_div_assoc]

private theorem fibreChangeLinear_injective (h : NonzeroBase) :
    Function.Injective (fibreChangeLinear h.val) :=
  Function.LeftInverse.injective (fibreChange_inv h.val h.property)

private def baseInverse (h : NonzeroBase) : NonzeroBase := ⟨h.val⁻¹, inv_ne_zero h.property⟩

private theorem continuous_baseInverse : Continuous baseInverse :=
  (continuous_subtype_val.inv₀ fun h => h.property).subtype_mk _

def overlapTransition (p : OverlapAmbient) : OverlapAmbient :=
  (baseInverse p.1, Projectivization.map (fibreChangeLinear p.1.val) (fibreChangeLinear_injective p.1) p.2)

theorem fibreChange_ne_zero (h : NonzeroBase) (v : FibreNonzero) : fibreChange h.val v.val ≠ 0 := by
  intro hz
  exact v.property ((fibreChangeLinear_injective h) (hz.trans (map_zero _).symm))

theorem overlapTransition_mk (h : NonzeroBase) (v : FibreNonzero) :
    overlapTransition (h, project v) =
      (⟨h.val⁻¹, inv_ne_zero h.property⟩, Projectivization.mk ℂ (fibreChange h.val v.val)
        (fibreChange_ne_zero h v)) := by
  apply Prod.ext rfl
  rfl

theorem continuous_overlapTransition : Continuous overlapTransition := by
  let q : NonzeroBase × FibreNonzero → OverlapAmbient := Prod.map id project
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.id.prodMap ProjectiveZeroLocus.isOpenQuotientMap_projectivization_mk'
  apply hq.isQuotientMap.continuous_iff.mpr
  have hf : Continuous (fun p : NonzeroBase × FibreNonzero => fibreChange p.1.val p.2.val) := by
    apply continuous_pi
    intro j
    have hv (i : Fin 5) : Continuous (fun p : NonzeroBase × FibreNonzero => p.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hd : Continuous (fun p : NonzeroBase × FibreNonzero => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    fin_cases j
    · change Continuous (fun p : NonzeroBase × FibreNonzero => p.1.val * p.2.val 0)
      exact hd.mul (hv 0)
    · simpa [fibreChange] using hv 1
    · simpa [fibreChange] using hv 2
    · change Continuous (fun p : NonzeroBase × FibreNonzero => p.1.val * p.2.val 3)
      exact hd.mul (hv 3)
    · change Continuous (fun p : NonzeroBase × FibreNonzero => p.2.val 4 / p.1.val)
      exact (hv 4).div hd (fun p => p.1.property)
  have hn (p : NonzeroBase × FibreNonzero) : fibreChange p.1.val p.2.val ≠ 0 := by
    intro hz
    exact p.2.property ((fibreChangeLinear_injective p.1) (hz.trans (map_zero _).symm))
  exact (continuous_baseInverse.comp continuous_fst).prodMk
    ((ProjectiveCompactness.continuous_projectivization_mk' ℂ Fibre).comp (hf.subtype_mk hn))

theorem overlapTransition_involutive : Function.Involutive overlapTransition := by
  rintro ⟨h, p⟩
  apply Prod.ext
  · exact Subtype.ext (inv_inv h.val)
  · induction p using Projectivization.ind with
    | h v hv =>
      simp only [overlapTransition, Projectivization.map_mk, baseInverse]
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨1, ?_⟩
      change (1 : ℂ) • v = fibreChange h.val⁻¹ (fibreChange h.val v)
      rw [one_smul, fibreChange_inv h.val h.property]

def overlapAmbientHomeomorphism : OverlapAmbient ≃ₜ OverlapAmbient where
  toFun := overlapTransition
  invFun := overlapTransition
  left_inv := overlapTransition_involutive
  right_inv := overlapTransition_involutive
  continuous_toFun := continuous_overlapTransition
  continuous_invFun := continuous_overlapTransition

theorem fibreTransition_equation (h : ℂ) (hh : h ≠ 0) (v : Fibre) :
    infinityEquation h⁻¹ (fibreChange h v) = h⁻¹ * finiteEquation h v := by
  rw [infinityEquation, scaledCubicInfinity_transition _ _ _ _ _ _ (inv_ne_zero hh)]
  simp [finiteEquation, fibreChange, div_eq_mul_inv, hh]

theorem fibreTransition_equation_reverse (k : ℂ) (hk : k ≠ 0) (v : Fibre) :
    finiteEquation k⁻¹ (fibreChange k v) = k⁻¹ * infinityEquation k v := by
  have h := fibreTransition_equation k⁻¹ (inv_ne_zero hk) (fibreChange k v)
  rw [inv_inv, fibreChange_inv k hk] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

/-- The finite projective chart on the overlap `h ≠ 0`. -/
abbrev FiniteOverlap := {p : OverlapAmbient // (p.1.val, p.2) ∈ finiteProjectiveLocus}

/-- The infinity projective chart on the overlap `k ≠ 0`. -/
abbrev InfinityOverlap := {p : OverlapAmbient // (p.1.val, p.2) ∈ infinityProjectiveLocus}

theorem overlap_mem_iff (p : OverlapAmbient) : (p.1.val, p.2) ∈ finiteProjectiveLocus ↔
    ((overlapTransition p).1.val, (overlapTransition p).2) ∈ infinityProjectiveLocus := by
  rcases p with ⟨h, p⟩
  induction p using Projectivization.ind with
  | h v hv =>
      simp only [overlapTransition, Projectivization.map_mk, baseInverse]
      have hn : fibreChangeLinear h.val v ≠ 0 := by
        intro he
        exact hv ((fibreChangeLinear_injective h) (he.trans (map_zero _).symm))
      have hfinite := finiteProjectiveLocus_mk h.val ⟨v, hv⟩
      have hinfty := infinityProjectiveLocus_mk h.val⁻¹ ⟨fibreChangeLinear h.val v, hn⟩
      exact hfinite.trans ((show finiteEquation h.val v = 0 ↔
        infinityEquation h.val⁻¹ (fibreChange h.val v) = 0 by
        rw [fibreTransition_equation h.val h.property, mul_eq_zero, or_iff_right (inv_ne_zero h.property)]).trans
        hinfty.symm)

/-- The exact overlap maps the finite cubic hypersurface homeomorphically onto the infinity hypersurface. -/
def projectiveOverlapHomeomorphism : FiniteOverlap ≃ₜ InfinityOverlap :=
  overlapAmbientHomeomorphism.subtype overlap_mem_iff

abbrev FiniteChart := ↥finiteProjectiveLocus
abbrev InfinityChart := ↥infinityProjectiveLocus

private abbrev Overlap (S : Set Ambient) := {p : OverlapAmbient // (p.1.val, p.2) ∈ S}

private def includeOverlap (S : Set Ambient) (p : Overlap S) : S :=
  ⟨(p.val.1.val, p.val.2), p.property⟩

private def liftOverlap (S : Set Ambient) (p : S) (hp : p.val.1 ≠ 0) : Overlap S :=
  ⟨(⟨p.val.1, hp⟩, p.val.2), p.property⟩

private def overlapChartHomeomorphism (S : Set Ambient) : Overlap S ≃ₜ {p : S // p.val.1 ≠ 0} where
  toFun p := ⟨includeOverlap S p, p.val.1.property⟩
  invFun p := liftOverlap S p.val p.property
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h₁ : Continuous (fun p : Overlap S => p.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h₂ : Continuous (fun p : Overlap S => p.val.2) := continuous_snd.comp continuous_subtype_val
    exact ((h₁.prodMk h₂).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h₀ : Continuous (fun p : {p : S // p.val.1 ≠ 0} => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((continuous_fst.comp h₀).subtype_mk _).prodMk
      (continuous_snd.comp h₀)).subtype_mk _

private theorem includeOverlap_isOpenEmbedding (S : Set Ambient) : IsOpenEmbedding (includeOverlap S) := by
  have hU : IsOpen {p : S | p.val.1 ≠ 0} :=
    isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const
  exact hU.isOpenEmbedding_subtypeVal.comp (overlapChartHomeomorphism S).isOpenEmbedding

private abbrev includeFinite : FiniteOverlap → FiniteChart := includeOverlap finiteProjectiveLocus
private abbrev includeInfinity : InfinityOverlap → InfinityChart := includeOverlap infinityProjectiveLocus

private def identify (p : FiniteChart) (q : InfinityChart) : Prop :=
  ∃ r : FiniteOverlap, includeFinite r = p ∧ includeInfinity (projectiveOverlapHomeomorphism r) = q

private def glueRel : FiniteChart ⊕ InfinityChart → FiniteChart ⊕ InfinityChart → Prop
  | .inl p, .inl q => p = q
  | .inr p, .inr q => p = q
  | .inl p, .inr q => identify p q
  | .inr q, .inl p => identify p q

private theorem glueRel_equivalence : Equivalence glueRel := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (p | p) <;> rfl
  · rintro (p | p) (q | q) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  · rintro (p | p) (q | q) (r | r) h₁ h₂
    · exact h₁.trans h₂
    · exact h₁ ▸ h₂
    · obtain ⟨a, ha, hqa⟩ := (show identify p q from h₁)
      obtain ⟨b, hb, hqb⟩ := (show identify r q from h₂)
      have hab := projectiveOverlapHomeomorphism.injective
        ((includeOverlap_isOpenEmbedding infinityProjectiveLocus).injective (hqa.trans hqb.symm))
      exact ha.symm.trans ((congrArg includeFinite hab).trans hb)
    · exact h₂.symm ▸ h₁
    · exact h₂.symm ▸ h₁
    · obtain ⟨a, hqa, ha⟩ := (show identify q p from h₁)
      obtain ⟨b, hqb, hb⟩ := (show identify q r from h₂)
      have hab := (includeOverlap_isOpenEmbedding finiteProjectiveLocus).injective (hqa.trans hqb.symm)
      exact ha.symm.trans ((congrArg (includeInfinity ∘ projectiveOverlapHomeomorphism) hab).trans hb)
    · exact h₁ ▸ h₂
    · exact h₁.trans h₂

private def glueSetoid : Setoid (FiniteChart ⊕ InfinityChart) := ⟨glueRel, glueRel_equivalence⟩

local instance : Setoid (FiniteChart ⊕ InfinityChart) := glueSetoid

/-- The analytic space obtained by gluing the two projective witness charts
along exactly their common nonzero-base loci. -/
abbrev CompactWitness := Quotient glueSetoid

private abbrev glueQuotient : FiniteChart ⊕ InfinityChart → CompactWitness := Quotient.mk'

def finiteChartInclusion (p : FiniteChart) : CompactWitness := glueQuotient (.inl p)

def infinityChartInclusion (p : InfinityChart) : CompactWitness := glueQuotient (.inr p)

theorem finiteChartInclusion_injective : Function.Injective finiteChartInclusion :=
  fun _ _ h => Quotient.exact h

theorem infinityChartInclusion_injective : Function.Injective infinityChartInclusion :=
  fun _ _ h => Quotient.exact h

theorem finiteChartInclusion_eq_infinityChartInclusion_iff (p : FiniteChart) (q : InfinityChart) :
    finiteChartInclusion p = infinityChartInclusion q ↔
      ∃ r : FiniteOverlap, includeFinite r = p ∧ includeInfinity (projectiveOverlapHomeomorphism r) = q := by
  refine ⟨Quotient.exact, ?_⟩
  intro h
  exact Quotient.sound (show glueRel (.inl p) (.inr q) from h)

theorem continuous_finiteChartInclusion : Continuous finiteChartInclusion :=
  continuous_quotient_mk'.comp continuous_inl

theorem continuous_infinityChartInclusion : Continuous infinityChartInclusion :=
  continuous_quotient_mk'.comp continuous_inr

theorem finiteChartInclusion_isOpenEmbedding : IsOpenEmbedding finiteChartInclusion := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_finiteChartInclusion finiteChartInclusion_injective
  intro U hU
  have hcross : infinityChartInclusion ⁻¹' (finiteChartInclusion '' U) =
      includeInfinity '' (projectiveOverlapHomeomorphism '' (includeFinite ⁻¹' U)) := by
    ext q
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨r, hr, hq⟩ := (finiteChartInclusion_eq_infinityChartInclusion_iff p q).mp he
      exact ⟨projectiveOverlapHomeomorphism r, ⟨r, by change includeFinite r ∈ U; rwa [hr], rfl⟩, hq⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, hq⟩
      exact ⟨includeFinite r, hr, (finiteChartInclusion_eq_infinityChartInclusion_iff _ _).mpr
        ⟨r, rfl, hq⟩⟩
  apply (show IsQuotientMap glueQuotient from isQuotientMap_quotient_mk').isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  change IsOpen (finiteChartInclusion ⁻¹' (finiteChartInclusion '' U)) ∧
    IsOpen (infinityChartInclusion ⁻¹' (finiteChartInclusion '' U))
  rw [preimage_image_eq U finiteChartInclusion_injective, hcross]
  exact ⟨hU, (includeOverlap_isOpenEmbedding infinityProjectiveLocus).isOpenMap _
    (projectiveOverlapHomeomorphism.isOpenMap _
      (hU.preimage (includeOverlap_isOpenEmbedding finiteProjectiveLocus).continuous))⟩

theorem infinityChartInclusion_isOpenEmbedding : IsOpenEmbedding infinityChartInclusion := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_infinityChartInclusion infinityChartInclusion_injective
  intro U hU
  have hcross : finiteChartInclusion ⁻¹' (infinityChartInclusion '' U) =
      includeFinite '' (projectiveOverlapHomeomorphism.symm '' (includeInfinity ⁻¹' U)) := by
    ext p
    constructor
    · rintro ⟨q, hq, he⟩
      obtain ⟨r, hp, hr⟩ := (finiteChartInclusion_eq_infinityChartInclusion_iff p q).mp he.symm
      have hu : projectiveOverlapHomeomorphism r ∈ includeInfinity ⁻¹' U := by
        change includeInfinity (projectiveOverlapHomeomorphism r) ∈ U
        rwa [hr]
      exact ⟨r, ⟨projectiveOverlapHomeomorphism r, hu,
        projectiveOverlapHomeomorphism.symm_apply_apply r⟩, hp⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, hp⟩
      refine ⟨includeInfinity r, hr,
        ((finiteChartInclusion_eq_infinityChartInclusion_iff _ _).mpr ?_).symm⟩
      exact ⟨projectiveOverlapHomeomorphism.symm r, hp,
        congrArg includeInfinity (projectiveOverlapHomeomorphism.apply_symm_apply r)⟩
  apply (show IsQuotientMap glueQuotient from isQuotientMap_quotient_mk').isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  change IsOpen (finiteChartInclusion ⁻¹' (infinityChartInclusion '' U)) ∧
    IsOpen (infinityChartInclusion ⁻¹' (infinityChartInclusion '' U))
  rw [hcross, preimage_image_eq U infinityChartInclusion_injective]
  exact ⟨(includeOverlap_isOpenEmbedding finiteProjectiveLocus).isOpenMap _
    (projectiveOverlapHomeomorphism.symm.isOpenMap _
      (hU.preimage (includeOverlap_isOpenEmbedding infinityProjectiveLocus).continuous)), hU⟩

private def smallBase (S : Set Ambient) : Set S := {p | ‖p.val.1‖ ≤ 1}

private theorem isCompact_smallBase (S : Set Ambient) (hS : IsClosed S) : IsCompact (smallBase S) := by
  have he : smallBase S = Subtype.val ⁻¹'
      (Metric.closedBall (0 : ℂ) 1 ×ˢ (univ : Set ProjectiveFibre)) := by
    ext p
    simp [smallBase, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact hS.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_closedBall _ _).prod isCompact_univ)

private theorem smallBase_cover :
    finiteChartInclusion '' smallBase finiteProjectiveLocus ∪
      infinityChartInclusion '' smallBase infinityProjectiveLocus = (univ : Set CompactWitness) := by
  apply eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | _ q =>
    rcases q with p | p
    · by_cases hp : ‖p.val.1‖ ≤ 1
      · exact Or.inl ⟨p, hp, rfl⟩
      · have hzero : p.val.1 ≠ 0 := by intro h; simp [h] at hp
        let r := liftOverlap finiteProjectiveLocus p hzero
        let p' := includeInfinity (projectiveOverlapHomeomorphism r)
        have hp' : p' ∈ smallBase infinityProjectiveLocus := by
          change ‖p.val.1⁻¹‖ ≤ 1
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hp))
        exact Or.inr ⟨p', hp', ((finiteChartInclusion_eq_infinityChartInclusion_iff p p').2
          ⟨r, rfl, rfl⟩).symm⟩
    · by_cases hp : ‖p.val.1‖ ≤ 1
      · exact Or.inr ⟨p, hp, rfl⟩
      · have hzero : p.val.1 ≠ 0 := by intro h; simp [h] at hp
        let r := liftOverlap infinityProjectiveLocus p hzero
        let r' := projectiveOverlapHomeomorphism.symm r
        let p' := includeFinite r'
        have hp' : p' ∈ smallBase finiteProjectiveLocus := by
          change ‖p.val.1⁻¹‖ ≤ 1
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hp))
        refine Or.inl ⟨p', hp', (finiteChartInclusion_eq_infinityChartInclusion_iff p' p).2
          ⟨r', rfl, ?_⟩⟩
        exact congrArg includeInfinity (projectiveOverlapHomeomorphism.apply_symm_apply r)

theorem compactWitness_compactSpace : CompactSpace CompactWitness := by
  apply isCompact_univ_iff.mp
  rw [← smallBase_cover]
  exact ((isCompact_smallBase _ isClosed_finiteProjectiveLocus).image continuous_finiteChartInclusion).union
    ((isCompact_smallBase _ isClosed_infinityProjectiveLocus).image continuous_infinityChartInclusion)

private def affineFibre (p : WitnessAffine) : FibreNonzero :=
  ⟨![1, p.val 1, p.val 2, p.val 3, p.val 4], by
    intro he
    have hz := congrFun he 0
    simp at hz⟩

/-- The chart of homogeneous fibre coordinate `e=1` maps into the finite projective chart. -/
def affineWitnessToFiniteChart (p : WitnessAffine) : FiniteChart :=
  ⟨(p.val 0, project (affineFibre p)), (finiteProjectiveLocus_mk _ _).mpr p.property⟩

def compactWitnessPoint0 : CompactWitness := finiteChartInclusion (affineWitnessToFiniteChart witnessAffinePoint0)

def compactWitnessPoint1 : CompactWitness := finiteChartInclusion (affineWitnessToFiniteChart witnessAffinePoint1)

theorem compactWitnessPoints_ne : compactWitnessPoint0 ≠ compactWitnessPoint1 := by
  intro he
  have hf := finiteChartInclusion_injective he
  have h := congrArg (fun a : FiniteChart => a.val.1) hf
  norm_num [affineWitnessToFiniteChart, witnessAffinePoint0, witnessAffinePoint1,
    witnessPoint0Coordinates, witnessPoint1Coordinates] at h

theorem isClosed_compactWitness_of_finite {S : Set CompactWitness} (hS : S.Finite) : IsClosed S := by
  apply (show IsQuotientMap glueQuotient from isQuotientMap_quotient_mk').isCoinducing.isClosed_preimage.mp
  rw [isClosed_sum_iff]
  exact ⟨(hS.preimage finiteChartInclusion_injective.injOn).isClosed,
    (hS.preimage infinityChartInclusion_injective.injOn).isClosed⟩

abbrev compactWitnessTop : TopCat.{0} := TopCat.of CompactWitness

def compactWitnessPoints : Set CompactWitness := {compactWitnessPoint0, compactWitnessPoint1}

/-- The open complement of the two points calculated in the projective Jacobian check. -/
def compactWitnessRegularOpen : Opens compactWitnessTop :=
  ⟨compactWitnessPointsᶜ, (isClosed_compactWitness_of_finite ((Set.finite_singleton _).insert _)).isOpen_compl⟩

def compactWitnessRegularInclusion : (Opens.toTopCat compactWitnessTop).obj compactWitnessRegularOpen ⟶
    compactWitnessTop := compactWitnessRegularOpen.inclusion'

theorem compactWitnessRegularInclusion_isOpenEmbedding :
    IsOpenEmbedding compactWitnessRegularInclusion := compactWitnessRegularOpen.isOpenEmbedding

/-- The rational Deligne complex for the given open complement on the compact witness. -/
def compactWitnessDeligneComplex := Mumford.DeligneIntersectionComplex.deligneComplex
  compactWitnessRegularInclusion compactWitnessRegularInclusion_isOpenEmbedding 4

/-- The unshifted rational intersection cohomology object of the compact witness. -/
def compactWitnessIntersectionCohomology (n : ℤ) : ModuleCat.{0} ℚ :=
  Mumford.DeligneIntersectionComplex.rationalIntersectionCohomology
    compactWitnessRegularInclusion compactWitnessRegularInclusion_isOpenEmbedding 4 n

abbrev compactWitnessIH4 := compactWitnessIntersectionCohomology 4

private def jacobianCoordinates (h : ℂ) (v : Fibre) : Fin 6 → ℂ :=
  ![h, v 0, v 1, v 2, v 3, v 4]

private theorem fibre_vector_ne_zero (v : FibreNonzero) :
    (![v.val 0, v.val 1, v.val 2, v.val 3, v.val 4] : Fibre) ≠ 0 := by
  have h : (![v.val 0, v.val 1, v.val 2, v.val 3, v.val 4] : Fibre) = v.val := by
    funext j
    fin_cases j <;> rfl
  rw [h]
  exact v.property

private theorem infinityPartial_fibre_transition (k : ℂ) (v : Fibre) (hk : k ≠ 0) (j : Fin 5) :
    infinityPartialDerivative j.succ (jacobianCoordinates k v) =
      (![k ^ 2, k, k, k ^ 2, 1] : Fin 5 → ℂ) j *
        finitePartialDerivative j.succ (jacobianCoordinates k⁻¹ (fibreChange k v)) := by
  fin_cases j <;> simp [jacobianCoordinates, fibreChange, infinityPartialDerivative,
    finitePartialDerivative, scaledCubicEquation, scaledCubicInfinity, pderiv_ofNat, smul_eq_mul] <;>
    field_simp

private theorem infinityPartial_base_transition (k : ℂ) (v : Fibre) (hk : k ≠ 0) :
    infinityPartialDerivative 0 (jacobianCoordinates k v) =
      finiteEquation k⁻¹ (fibreChange k v) -
        k⁻¹ * finitePartialDerivative 0 (jacobianCoordinates k⁻¹ (fibreChange k v)) +
        k * v 0 * finitePartialDerivative 1 (jacobianCoordinates k⁻¹ (fibreChange k v)) +
        k * v 3 * finitePartialDerivative 4 (jacobianCoordinates k⁻¹ (fibreChange k v)) -
        (v 4 / k) * finitePartialDerivative 5 (jacobianCoordinates k⁻¹ (fibreChange k v)) := by
  simp [jacobianCoordinates, fibreChange, infinityPartialDerivative, finitePartialDerivative, finiteEquation,
    scaledCubicEquation, scaledCubicInfinity, pderiv_ofNat, smul_eq_mul]
  field_simp
  ring

/-- On the overlap, the two projective Jacobian systems give the same locus. -/
theorem infinityJacobian_overlap_iff (k : ℂ) (hk : k ≠ 0) (v : Fibre) :
    InfinityJacobianVanishing (jacobianCoordinates k v) ↔
      FiniteJacobianVanishing (jacobianCoordinates k⁻¹ (fibreChange k v)) := by
  let vf := jacobianCoordinates k⁻¹ (fibreChange k v)
  have heq : infinityEquation k v = k * finiteEquation k⁻¹ (fibreChange k v) := by
    simpa [infinityEquation, finiteEquation, fibreChange, one_div] using
      scaledCubicInfinity_transition k (v 0) (v 1) (v 2) (v 3) (v 4) hk
  have hscale (j : Fin 5) : (![k ^ 2, k, k, k ^ 2, 1] : Fin 5 → ℂ) j ≠ 0 := by
    fin_cases j <;> simp [hk]
  constructor
  · intro H
    have hEq : finiteEquation k⁻¹ (fibreChange k v) = 0 := by
      have h := H.1
      change infinityEquation k v = 0 at h
      rw [heq, mul_eq_zero] at h
      exact h.resolve_left hk
    have hp (j : Fin 5) : finitePartialDerivative j.succ vf = 0 := by
      have h := H.2 j.succ
      rw [infinityPartial_fibre_transition k v hk, mul_eq_zero] at h
      exact h.resolve_left (hscale j)
    have hb : finitePartialDerivative 0 vf = 0 := by
      have h := H.2 0
      rw [infinityPartial_base_transition k v hk, hEq] at h
      change 0 - k⁻¹ * finitePartialDerivative 0 vf + k * v 0 * finitePartialDerivative 1 vf +
        k * v 3 * finitePartialDerivative 4 vf - (v 4 / k) * finitePartialDerivative 5 vf = 0 at h
      have hp₁ : finitePartialDerivative 1 vf = 0 := hp 0
      have hp₄ : finitePartialDerivative 4 vf = 0 := hp 3
      have hp₅ : finitePartialDerivative 5 vf = 0 := hp 4
      rw [hp₁, hp₄, hp₅] at h
      simp only [mul_zero, zero_sub, add_zero, sub_zero, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero hk)
    exact ⟨hEq, Fin.cases hb hp⟩
  · intro H
    have hEq : finiteEquation k⁻¹ (fibreChange k v) = 0 := H.1
    have hI : infinityEquation k v = 0 := by
      rw [heq, hEq, mul_zero]
    refine ⟨hI, Fin.cases ?_ (fun j => ?_)⟩
    · rw [infinityPartial_base_transition k v hk, hEq]
      simp only [H.2, mul_zero, sub_zero, add_zero]
    · rw [infinityPartial_fibre_transition k v hk, H.2, mul_zero]

def finiteChartJacobianPoint (p : FiniteChart) : Prop :=
  ∃ v : FibreNonzero, project v = p.val.2 ∧ FiniteJacobianVanishing (jacobianCoordinates p.val.1 v.val)

def infinityChartJacobianPoint (p : InfinityChart) : Prop :=
  ∃ v : FibreNonzero, project v = p.val.2 ∧ InfinityJacobianVanishing (jacobianCoordinates p.val.1 v.val)

theorem finiteChartJacobianPoint_iff (p : FiniteChart) : finiteChartJacobianPoint p ↔
    p = affineWitnessToFiniteChart witnessAffinePoint0 ∨ p = affineWitnessToFiniteChart witnessAffinePoint1 := by
  constructor
  · rintro ⟨v, hv, hj⟩
    rcases (finiteJacobian_projective_iff _ _ _ _ _ _ (fibre_vector_ne_zero v)).mp hj with
      ⟨_, hh, hb, hf, hx, hz⟩ | ⟨_, hh, hb, hf, hx, hz⟩
    · apply Or.inl
      apply Subtype.ext
      apply Prod.ext hh
      rw [← hv]
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨v.val 0, ?_⟩
      funext j
      fin_cases j <;> simp [witnessAffinePoint0, witnessPoint0Coordinates, hb, hf, hx, hz]
    · apply Or.inr
      apply Subtype.ext
      apply Prod.ext hh
      rw [← hv]
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨v.val 0, ?_⟩
      funext j
      fin_cases j <;> simp [witnessAffinePoint1, witnessPoint1Coordinates, hb, hf, hx, hz]
  · rintro (rfl | rfl)
    · exact ⟨affineFibre witnessAffinePoint0, rfl, jacobian_o0⟩
    · exact ⟨affineFibre witnessAffinePoint1, rfl, jacobian_o1⟩

/-- The Jacobian locus of the compact witness, using both projective charts. -/
def compactWitnessJacobianPoints : Set CompactWitness :=
  finiteChartInclusion '' {p | finiteChartJacobianPoint p} ∪
    infinityChartInclusion '' {p | infinityChartJacobianPoint p}

theorem compactWitnessJacobianPoints_eq : compactWitnessJacobianPoints = compactWitnessPoints := by
  ext x
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, ⟨v, hv, hj⟩, rfl⟩)
    · rcases (finiteChartJacobianPoint_iff p).mp hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have hk : p.val.1 ≠ 0 := by
        intro hzero
        have hJ := hj
        change InfinityJacobianVanishing (jacobianCoordinates p.val.1 v.val) at hJ
        rw [hzero] at hJ
        exact infinityJacobian_k_zero_nonsingular_all _ _ _ _ _ (fibre_vector_ne_zero v) hJ
      let r := liftOverlap infinityProjectiveLocus p hk
      let r' := projectiveOverlapHomeomorphism.symm r
      let q := includeFinite r'
      have hq : finiteChartJacobianPoint q := by
        have hn : fibreChange p.val.1 v.val ≠ 0 := by
          intro hzero
          exact v.property ((fibreChangeLinear_injective ⟨p.val.1, hk⟩)
            (hzero.trans (map_zero _).symm))
        refine ⟨⟨fibreChange p.val.1 v.val, hn⟩, ?_,
          (infinityJacobian_overlap_iff p.val.1 hk v.val).mp hj⟩
        change project ⟨fibreChange p.val.1 v.val, hn⟩ =
          Projectivization.map (fibreChangeLinear p.val.1) (fibreChangeLinear_injective ⟨p.val.1, hk⟩) p.val.2
        rw [← hv]
        rfl
      have heq := (finiteChartInclusion_eq_infinityChartInclusion_iff q p).mpr
        ⟨r', rfl, congrArg includeInfinity (projectiveOverlapHomeomorphism.apply_symm_apply r)⟩
      rw [← heq]
      rcases (finiteChartJacobianPoint_iff q).mp hq with h₀ | h₁
      · exact Or.inl (congrArg finiteChartInclusion h₀)
      · exact Or.inr (congrArg finiteChartInclusion h₁)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, (finiteChartJacobianPoint_iff _).mpr (Or.inl rfl), rfl⟩
    · exact Or.inl ⟨_, (finiteChartJacobianPoint_iff _).mpr (Or.inr rfl), rfl⟩

theorem mem_compactWitnessRegularOpen (p : CompactWitness) :
    p ∈ compactWitnessRegularOpen ↔ p ∉ compactWitnessJacobianPoints := by
  change p ∉ compactWitnessPoints ↔ _
  rw [compactWitnessJacobianPoints_eq]

def signVector (v : Fibre) : Fibre := ![v 0, v 1, v 2, v 3, -v 4]

private theorem signVector_involutive : Function.Involutive signVector := by
  intro v
  funext j
  fin_cases j <;> simp [signVector]

private def signLinear : Fibre →ₗ[ℂ] Fibre where
  toFun := signVector
  map_add' v w := by funext j; fin_cases j <;> simp [signVector, add_comm]
  map_smul' u v := by funext j; fin_cases j <;> simp [signVector, Pi.smul_apply, smul_eq_mul]

private theorem signLinear_injective : Function.Injective signLinear := signVector_involutive.injective

private theorem continuous_signLinear : Continuous signLinear := by
  change Continuous signVector
  apply continuous_pi
  intro j
  fin_cases j <;> simp [signVector] <;> fun_prop

def projectiveSign : ProjectiveFibre → ProjectiveFibre :=
  Projectivization.map signLinear signLinear_injective

theorem projectiveSign_mk_eq {v : FibreNonzero} (w : FibreNonzero) (c : ℂ)
    (h : w.val = c • signVector v.val) :
    projectiveSign (Projectivization.mk' ℂ v) = Projectivization.mk' ℂ w := by
  change projectiveSign (Projectivization.mk ℂ v.val v.property) = Projectivization.mk ℂ w.val w.property
  rw [projectiveSign, Projectivization.map_mk]
  symm
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, h.symm⟩

theorem continuous_projectiveSign : Continuous projectiveSign :=
  ProjectiveCoordinateChanges.continuous_projectivization_map _ _ continuous_signLinear

theorem projectiveSign_involutive : Function.Involutive projectiveSign := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [projectiveSign, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    change (1 : ℂ) • v = signVector (signVector v)
    rw [one_smul, signVector_involutive]

theorem projectiveSign_overlap (p : OverlapAmbient) :
    (overlapTransition (p.1, projectiveSign p.2)).2 = projectiveSign (overlapTransition p).2 := by
  rcases p with ⟨h, p⟩
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [overlapTransition, projectiveSign, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    change (1 : ℂ) • signVector (fibreChange h.val v) = fibreChange h.val (signVector v)
    rw [one_smul]
    funext j
    fin_cases j <;> simp [signVector, fibreChange, neg_div]

private theorem mem_projectiveLocus_sign (eq : ℂ → Fibre → ℂ)
    (hscale : ∀ (h u : ℂ) (v : Fibre), eq h (u • v) = u ^ 3 * eq h v)
    (hsign : ∀ (h : ℂ) (v : Fibre), eq h (signVector v) = eq h v) (p : Ambient) :
    p ∈ projectiveLocus eq → (p.1, projectiveSign p.2) ∈ projectiveLocus eq := by
  rintro ⟨⟨h, v⟩, hp, rfl⟩
  have hn : signLinear v.val ≠ 0 := fun he => v.property (signLinear_injective (he.trans (map_zero _).symm))
  exact (mem_projectiveLocus_mk eq hscale h ⟨signLinear v.val, hn⟩).mpr (by
    change eq h (signVector v.val) = 0
    rw [hsign]
    exact hp)

private theorem mem_finite_sign (p : Ambient) (h : p ∈ finiteProjectiveLocus) :
    (p.1, projectiveSign p.2) ∈ finiteProjectiveLocus :=
  mem_projectiveLocus_sign finiteEquation finiteEquation_scaling
    (by intro a v; simp [finiteEquation, scaledCubicEquation, signVector]) p h

private theorem mem_infinity_sign (p : Ambient) (h : p ∈ infinityProjectiveLocus) :
    (p.1, projectiveSign p.2) ∈ infinityProjectiveLocus :=
  mem_projectiveLocus_sign infinityEquation infinityEquation_scaling
    (by intro a v; simp [infinityEquation, scaledCubicInfinity, signVector]) p h

private def finiteSign (p : FiniteChart) : FiniteChart :=
  ⟨(p.val.1, projectiveSign p.val.2), mem_finite_sign p.val p.property⟩

private def infinitySign (p : InfinityChart) : InfinityChart :=
  ⟨(p.val.1, projectiveSign p.val.2), mem_infinity_sign p.val p.property⟩

set_option maxHeartbeats 1600000 in
private theorem identify_sign {p : FiniteChart} {q : InfinityChart} (h : identify p q) :
    identify (finiteSign p) (infinitySign q) := by
  obtain ⟨r, hp, hq⟩ := h
  let r' : FiniteOverlap := ⟨(r.val.1, projectiveSign r.val.2), mem_finite_sign _ r.property⟩
  have hFinite : includeFinite r' = finiteSign (includeFinite r) := rfl
  have hInfinity : includeInfinity (projectiveOverlapHomeomorphism r') =
      infinitySign (includeInfinity (projectiveOverlapHomeomorphism r)) := by
    apply Subtype.ext
    exact Prod.ext rfl (projectiveSign_overlap r.val)
  exact ⟨r', hFinite.trans (congrArg finiteSign hp), hInfinity.trans (congrArg infinitySign hq)⟩

private def gluedSign : CompactWitness → CompactWitness :=
  Quotient.map (Sum.map finiteSign infinitySign) (by
    rintro (p | p) (q | q) h
    · exact congrArg finiteSign h
    · exact identify_sign h
    · exact identify_sign h
    · exact congrArg infinitySign h)

private theorem gluedSign_involutive : Function.Involutive gluedSign := by
  intro p
  induction p using Quotient.inductionOn with
  | _ p =>
    rcases p with p | p
    · change finiteChartInclusion (finiteSign (finiteSign p)) = finiteChartInclusion p
      exact congrArg finiteChartInclusion (Subtype.ext (Prod.ext rfl (projectiveSign_involutive p.val.2)))
    · change infinityChartInclusion (infinitySign (infinitySign p)) = infinityChartInclusion p
      exact congrArg infinityChartInclusion (Subtype.ext (Prod.ext rfl (projectiveSign_involutive p.val.2)))

private theorem continuous_gluedSign : Continuous gluedSign := by
  apply (show IsQuotientMap glueQuotient from isQuotientMap_quotient_mk').continuous_iff.mpr
  have hF : Continuous finiteSign := by
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_projectiveSign.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hI : Continuous infinitySign := by
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_projectiveSign.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  exact continuous_quotient_mk'.comp (hF.sumMap hI)

/-- The sign of the covering coordinate gives a homeomorphism of order dividing
two on the actual compact quotient. -/
def compactWitnessInvolution : CompactWitness ≃ₜ CompactWitness where
  toFun := gluedSign
  invFun := gluedSign
  left_inv := gluedSign_involutive
  right_inv := gluedSign_involutive
  continuous_toFun := continuous_gluedSign
  continuous_invFun := continuous_gluedSign

theorem compactWitnessInvolution_involutive : Function.Involutive compactWitnessInvolution :=
  gluedSign_involutive

private theorem sign_affineFibre_fix (p : WitnessAffine) (hz : p.val 4 = 0) :
    compactWitnessInvolution (finiteChartInclusion (affineWitnessToFiniteChart p)) =
      finiteChartInclusion (affineWitnessToFiniteChart p) := by
  change finiteChartInclusion (finiteSign (affineWitnessToFiniteChart p)) = _
  apply congrArg finiteChartInclusion
  apply Subtype.ext
  change (p.val 0, projectiveSign (project (affineFibre p))) = (p.val 0, project (affineFibre p))
  apply congrArg (fun q : ProjectiveFibre => (p.val 0, q))
  have he : signVector (affineFibre p).val = (affineFibre p).val := by
    funext j
    fin_cases j <;> simp [signVector, affineFibre, hz]
  have hn : signVector (affineFibre p).val ≠ 0 := by
    rw [he]
    exact (affineFibre p).property
  change Projectivization.mk ℂ (signVector (affineFibre p).val) hn =
    Projectivization.mk ℂ (affineFibre p).val (affineFibre p).property
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul, he]

theorem compactWitnessInvolution_point0 : compactWitnessInvolution compactWitnessPoint0 = compactWitnessPoint0 :=
  sign_affineFibre_fix witnessAffinePoint0 rfl

theorem compactWitnessInvolution_point1 : compactWitnessInvolution compactWitnessPoint1 = compactWitnessPoint1 :=
  sign_affineFibre_fix witnessAffinePoint1 rfl

def compactWitnessRegularInvolution : compactWitnessRegularOpen ≃ₜ compactWitnessRegularOpen :=
  compactWitnessInvolution.subtype fun a => by
    change a ∉ compactWitnessPoints ↔ compactWitnessInvolution a ∉ compactWitnessPoints
    have h₀ : compactWitnessInvolution a = compactWitnessPoint0 ↔ a = compactWitnessPoint0 := by
      calc
        _ ↔ compactWitnessInvolution a = compactWitnessInvolution compactWitnessPoint0 := by
          rw [compactWitnessInvolution_point0]
        _ ↔ _ := compactWitnessInvolution.injective.eq_iff
    have h₁ : compactWitnessInvolution a = compactWitnessPoint1 ↔ a = compactWitnessPoint1 := by
      calc
        _ ↔ compactWitnessInvolution a = compactWitnessInvolution compactWitnessPoint1 := by
          rw [compactWitnessInvolution_point1]
        _ ↔ _ := compactWitnessInvolution.injective.eq_iff
    simp only [compactWitnessPoints, mem_insert_iff, mem_singleton_iff, h₀, h₁]

theorem compactWitnessRegularInclusion_equivariant :
    (TopCat.isoOfHomeo compactWitnessRegularInvolution).hom ≫ compactWitnessRegularInclusion =
      compactWitnessRegularInclusion ≫ (TopCat.isoOfHomeo compactWitnessInvolution).hom := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

end

end MumfordUpstream.CubicProjectiveTopology
