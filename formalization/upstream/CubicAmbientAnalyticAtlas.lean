import MumfordUpstream.CubicRelativePurity
import Mumford.CubicDivisorTransition
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Projective coordinate charts of the compact ambient space -/

namespace MumfordUpstream.CubicAmbientTopology

open Topology Filter Set CategoryTheory MvPolynomial
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev AmbientModel := Fin 5 → ℂ
abbrev AmbientChartIndex := Bool × Fin 5

private def patchIndexEquiv (p : Fin 5) : ProjectivePatchIndex p ≃ Fin 5 :=
  Fintype.equivFinOfCardEq (by fin_cases p <;> decide)

/-- A linear reindexing from the common model space to the coordinates in one chart. -/
def modelToPatch (p : Fin 5) : AmbientModel ≃L[ℂ] (ProjectivePatchIndex p → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun v i := v (patchIndexEquiv p i)
    invFun v i := v ((patchIndexEquiv p).symm i)
    left_inv v := by funext i; simp
    right_inv v := by funext i; simp
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def ambientChartParametrization (a : AmbientChartIndex) (x : AmbientModel) : CompactAmbient :=
  projectivePatchMap a.1 a.2 (modelToPatch a.2 x)

theorem ambientChartParametrization_isOpenEmbedding (a : AmbientChartIndex) :
    IsOpenEmbedding (ambientChartParametrization a) :=
  (projectivePatchMap_isOpenEmbedding a.1 a.2).comp (modelToPatch a.2).toHomeomorph.isOpenEmbedding

/-- The affine projective coordinate chart over the selected base chart. -/
def ambientAnalyticChart (a : AmbientChartIndex) : OpenPartialHomeomorph CompactAmbient AmbientModel :=
  ((ambientChartParametrization_isOpenEmbedding a).toOpenPartialHomeomorph (ambientChartParametrization a)).symm

theorem ambientAnalyticChart_source (a : AmbientChartIndex) :
    (ambientAnalyticChart a).source = range (ambientChartParametrization a) := by
  exact (ambientChartParametrization_isOpenEmbedding a).toOpenPartialHomeomorph_target _

theorem ambientAnalyticChart_target (a : AmbientChartIndex) : (ambientAnalyticChart a).target = univ := by
  exact (ambientChartParametrization_isOpenEmbedding a).toOpenPartialHomeomorph_source _

theorem ambientAnalyticChart_symm_apply (a : AmbientChartIndex) (x : AmbientModel) :
    (ambientAnalyticChart a).symm x = ambientChartParametrization a x :=
  congrFun ((ambientChartParametrization_isOpenEmbedding a).toOpenPartialHomeomorph_apply _) x

theorem ambientAnalyticCharts_cover (z : CompactAmbient) : ∃ a, z ∈ (ambientAnalyticChart a).source := by
  have hz : z ∈ finiteAmbientOpen ⊔ infinityAmbientOpen := by rw [ambientOpenCover]; exact trivial
  rcases hz with ⟨w, hw⟩ | ⟨w, hw⟩
  · obtain ⟨p, x, h⟩ := projectivePatchMap_lift false w
    refine ⟨(false, p), ?_⟩
    rw [ambientAnalyticChart_source]
    refine ⟨(modelToPatch p).symm x, ?_⟩
    simp only [ambientChartParametrization, ContinuousLinearEquiv.apply_symm_apply]
    exact h.trans hw
  · obtain ⟨p, x, h⟩ := projectivePatchMap_lift true w
    refine ⟨(true, p), ?_⟩
    rw [ambientAnalyticChart_source]
    refine ⟨(modelToPatch p).symm x, ?_⟩
    simp only [ambientChartParametrization, ContinuousLinearEquiv.apply_symm_apply]
    exact h.trans hw

/-- The charted space defined by the ten affine charts of the projective bundle. -/
instance compactAmbientChartedSpace : ChartedSpace AmbientModel CompactAmbient where
  atlas := range ambientAnalyticChart
  chartAt z := ambientAnalyticChart (Classical.choose (ambientAnalyticCharts_cover z))
  mem_chart_source z := Classical.choose_spec (ambientAnalyticCharts_cover z)
  chart_mem_atlas z := mem_range_self _

private def changedBase (a b : Bool) (h : ℂ) : ℂ := if a = b then h else h⁻¹
private def changedFibre (a b : Bool) (h : ℂ) (v : Fibre) : Fibre := if a = b then v else fibreChange h v

private theorem coordinates_of_base_change {h k : ℂ} {v w : FibreNonzero}
    (e : ∃ r : OverlapAmbient, (r.1.val, r.2) = (h, Projectivization.mk' ℂ v) ∧
      ((overlapTransition r).1.val, (overlapTransition r).2) = (k, Projectivization.mk' ℂ w)) :
    h ≠ 0 ∧ k = h⁻¹ ∧ ∃ u : ℂˣ, w.val = u • fibreChange h v.val := by
  obtain ⟨r, h₀, h₁⟩ := e
  have hr : r.1.val = h := congrArg Prod.fst h₀
  let a : NonzeroBase := ⟨h, hr ▸ r.1.property⟩
  have hs : r.2 = Projectivization.mk' ℂ v := congrArg (fun z : Ambient => z.2) h₀
  have e₀ : r = (a, Projectivization.mk' ℂ v) := Prod.ext (Subtype.ext hr) hs
  rw [e₀, overlapTransition_mk] at h₁
  have h₁' : Projectivization.mk' ℂ w =
      Projectivization.mk ℂ (fibreChange h v.val) (fibreChange_ne_zero a v) := (congrArg Prod.snd h₁).symm
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ w.property (fibreChange_ne_zero a v)).mp h₁'
  exact ⟨a.property, (congrArg Prod.fst h₁).symm, u, hu.symm⟩

private theorem coordinates_of_chart_equality {a b : Bool} {h k : ℂ} {v w : FibreNonzero}
    (e : chartInclusion a (h, Projectivization.mk' ℂ v) = chartInclusion b (k, Projectivization.mk' ℂ w)) :
    (a ≠ b → h ≠ 0) ∧ k = changedBase a b h ∧ ∃ u : ℂˣ, w.val = u • changedFibre a b h v.val := by
  by_cases hab : a = b
  · subst b
    have hh := (chartInclusion_isOpenEmbedding a).injective e
    have hl : Projectivization.mk' ℂ w = Projectivization.mk' ℂ v := (congrArg Prod.snd hh).symm
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ w.property v.property).mp hl
    refine ⟨fun h => False.elim (h rfl), ?_, u, ?_⟩
    · simpa [changedBase] using (congrArg Prod.fst hh).symm
    · simpa [changedFibre] using hu.symm
  · obtain ⟨hn, hb, u, hf⟩ : h ≠ 0 ∧ k = h⁻¹ ∧ ∃ u : ℂˣ, w.val = u • fibreChange h v.val := by
      apply coordinates_of_base_change
      cases a <;> cases b
      · exact False.elim (hab rfl)
      · exact ambientOverlap_of_eq e
      · obtain ⟨r, hr, hs⟩ := ambientOverlap_of_eq e.symm
        exact ⟨overlapTransition r, hs, by simpa only [overlapTransition_involutive r] using hr⟩
      · exact False.elim (hab rfl)
    exact ⟨fun _ => hn, by simpa [changedBase, hab] using hb, u, by simpa [changedFibre, hab] using hf⟩

private def normalizedTransition {p q : Fin 5} (a b : Bool) (x : ProjectivePatchIndex p → ℂ) :
    ProjectivePatchIndex q → ℂ := fun j =>
  let h := x (baseCoord p)
  let v := changedFibre a b h (fibreNormalized p x).val
  Fin.cases (fun _ => changedBase a b h) (fun j _ => v j / v q) j.val j.property

private theorem normalizedTransition_of_chart_equality {a b : Bool} {p q : Fin 5}
    {x : ProjectivePatchIndex p → ℂ} {y : ProjectivePatchIndex q → ℂ}
    (e : projectivePatchMap a p x = projectivePatchMap b q y) :
    (a ≠ b → x (baseCoord p) ≠ 0) ∧
      changedFibre a b (x (baseCoord p)) (fibreNormalized p x).val q ≠ 0 ∧
      y = normalizedTransition (q := q) a b x := by
  obtain ⟨h₀, h₁, u, h₂⟩ := coordinates_of_chart_equality e
  let v := changedFibre a b (x (baseCoord p)) (fibreNormalized p x).val
  have hU (j : Fin 5) : (fibreNormalized q y).val j = (u : ℂ) * v j := congrFun h₂ j
  have hq : (u : ℂ) * v q = 1 := by
    have hz := hU q
    simpa [fibreNormalized, dehomogenizedLift] using hz.symm
  have hq₀ : v q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    exact zero_ne_one hq
  refine ⟨h₀, hq₀, ?_⟩
  funext j
  obtain ⟨j, hj⟩ := j
  revert hj
  refine Fin.cases ?_ (fun j hj => ?_) j
  · intro _
    exact h₁
  · change y ⟨j.succ, hj⟩ = v j / v q
    have hjq : j ≠ q := fun h => hj (congrArg Fin.succ h)
    have hY : y ⟨j.succ, hj⟩ = (u : ℂ) * v j := by
      have hz := hU j
      simpa [fibreNormalized, dehomogenizedLift, hjq] using hz
    rw [hY, eq_div_iff hq₀]
    calc
      (u : ℂ) * v j * v q = ((u : ℂ) * v q) * v j := by ring
      _ = v j := by rw [hq, one_mul]

private def normalizedTransitionDomain (a b : Bool) (p q : Fin 5) : Set (ProjectivePatchIndex p → ℂ) :=
  {x | (a ≠ b → x (baseCoord p) ≠ 0) ∧
    changedFibre a b (x (baseCoord p)) (fibreNormalized p x).val q ≠ 0}

private theorem changedFibre_contDiffOn (a b : Bool) (p : Fin 5) (n : ℕ∞ω)
    (S : Set (ProjectivePatchIndex p → ℂ)) (hS : ∀ x ∈ S, a ≠ b → x (baseCoord p) ≠ 0) (j : Fin 5) :
    ContDiffOn ℂ n (fun x => changedFibre a b (x (baseCoord p)) (fibreNormalized p x).val j) S := by
  have hcoord (i : ProjectivePatchIndex p) : ContDiff ℂ n (fun x : ProjectivePatchIndex p → ℂ => x i) := by
    fun_prop
  have hh := (hcoord (baseCoord p)).contDiffOn (s := S)
  have hv (i : Fin 5) : ContDiffOn ℂ n (fun x : ProjectivePatchIndex p → ℂ => (fibreNormalized p x).val i) S := by
    by_cases hi : i = p
    · subst i
      simpa [fibreNormalized, dehomogenizedLift] using
        (contDiff_const : ContDiff ℂ n (fun _ : ProjectivePatchIndex p → ℂ => (1 : ℂ))).contDiffOn (s := S)
    · simpa [fibreNormalized, dehomogenizedLift, hi] using
        (hcoord ⟨i.succ, fun he => hi (Fin.succ_injective _ he)⟩).contDiffOn (s := S)
  by_cases hab : a = b
  · simpa [changedFibre, hab] using hv j
  · fin_cases j
    · simpa [changedFibre, hab, fibreChange] using hh.mul (hv 0)
    · simpa [changedFibre, hab, fibreChange] using hv 1
    · simpa [changedFibre, hab, fibreChange] using hv 2
    · simpa [changedFibre, hab, fibreChange] using hh.mul (hv 3)
    · simp only [changedFibre, ite_eq_right hab]
      exact (hv 4).div hh (fun x hx => hS x hx hab)

private theorem normalizedTransition_contDiffOn (a b : Bool) (p q : Fin 5) (n : ℕ∞ω) :
    ContDiffOn ℂ n (normalizedTransition (p := p) (q := q) a b) (normalizedTransitionDomain a b p q) := by
  let S := normalizedTransitionDomain a b p q
  have hcoord (j : ProjectivePatchIndex p) : ContDiff ℂ n (fun x : ProjectivePatchIndex p → ℂ => x j) := by
    fun_prop
  have hh := (hcoord (baseCoord p)).contDiffOn (s := S)
  have hb : ContDiffOn ℂ n (fun x => changedBase a b (x (baseCoord p))) S := by
    by_cases hab : a = b
    · simpa [changedBase, hab] using hh
    · simp only [changedBase, ite_eq_right hab]
      exact hh.inv (fun _ hx => hx.1 hab)
  have hW (j : Fin 5) : ContDiffOn ℂ n
      (fun x => changedFibre a b (x (baseCoord p)) (fibreNormalized p x).val j) S :=
    changedFibre_contDiffOn a b p n S (fun _ hx => hx.1) j
  apply contDiffOn_pi.mpr
  rintro ⟨j, hj⟩
  revert hj
  refine Fin.cases ?_ (fun j hj => ?_) j
  · intro _
    exact hb
  · exact (hW j).div (hW q) (fun _ hx => hx.2)

private theorem chartOverlapParametrizations (a b : AmbientChartIndex) (x : AmbientModel)
    (hx : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source) :
    ambientChartParametrization a x =
      ambientChartParametrization b (ambientAnalyticChart b (ambientChartParametrization a x)) := by
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hy := hx.2
  rw [Set.mem_preimage, ambientAnalyticChart_symm_apply] at hy
  rw [← ambientAnalyticChart_symm_apply b]
  exact ((ambientAnalyticChart b).left_inv hy).symm

/-- Every pair of affine bundle charts has a holomorphic transition. -/
theorem ambientAnalyticChart_transition_contDiffOn (a b : AmbientChartIndex) (n : ℕ∞ω) :
    ContDiffOn ℂ n ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b))
      (((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source) := by
  let S := ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source
  have changeData (x : AmbientModel) (hx : x ∈ S) :
      modelToPatch a.2 x ∈ normalizedTransitionDomain a.1 b.1 a.2 b.2 ∧
      modelToPatch b.2 (ambientAnalyticChart b (ambientChartParametrization a x)) =
        normalizedTransition (p := a.2) (q := b.2) a.1 b.1 (modelToPatch a.2 x) := by
    have he := chartOverlapParametrizations a b x hx
    obtain ⟨hh, hv, hw⟩ := normalizedTransition_of_chart_equality he
    exact ⟨⟨hh, hv⟩, hw⟩
  have hT := (normalizedTransition_contDiffOn a.1 b.1 a.2 b.2 n).comp
    (modelToPatch a.2).contDiff.contDiffOn (fun x hx => (changeData x hx).1)
  have hU := (modelToPatch b.2).symm.contDiff.comp_contDiffOn hT
  apply hU.congr
  intro x hx
  have he := congrArg (modelToPatch b.2).symm (changeData x hx).2
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, OpenPartialHomeomorph.trans_apply,
    ambientAnalyticChart_symm_apply] using he

/-- The compact ambient space with its analytic complex atlas. -/
instance compactAmbientIsManifold (n : ℕ∞ω) : IsManifold 𝓘(ℂ, AmbientModel) n CompactAmbient := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
    ambientAnalyticChart_transition_contDiffOn a b n

/-- The holomorphic function cutting out the cubic in an affine chart. -/
def ambientDefiningFunction (a : AmbientChartIndex) (x : AmbientModel) : ℂ :=
  eval (dehomogenizedLift a.2 (modelToPatch a.2 x)) (chartPolynomial a.1)

theorem ambientDefiningFunction_zero_iff (a : AmbientChartIndex) (x : AmbientModel) :
    ambientDefiningFunction a x = 0 ↔ ambientChartParametrization a x ∈ range witnessInclusion :=
  (projectivePatchMap_mem_iff _ _ _).symm

private theorem modelToPatch_coordinate_contDiff
    (p : Fin 5) (i : ProjectivePatchIndex p) (n : ℕ∞ω) :
    ContDiff ℂ n (fun x : AmbientModel => modelToPatch p x i) := by
  have hi : ContDiff ℂ n (fun v : ProjectivePatchIndex p → ℂ => v i) := by
    first
    | exact contDiff_apply ℂ (fun _ : ProjectivePatchIndex p => ℂ) i
    | exact contDiff_apply ℂ ℂ i
  exact hi.comp (modelToPatch p).contDiff

theorem ambientPolynomial_contDiff (a : AmbientChartIndex) (n : ℕ∞ω) (P : MvPolynomial (Fin 6) ℂ) :
    ContDiff ℂ n (fun x : AmbientModel => eval (dehomogenizedLift a.2 (modelToPatch a.2 x)) P) := by
  have hcoord (i : ProjectivePatchIndex a.2) :
      ContDiff ℂ n (fun x : AmbientModel => modelToPatch a.2 x i) :=
    modelToPatch_coordinate_contDiff a.2 i n
  have hl (i : Fin 6) :
      ContDiff ℂ n (fun x : AmbientModel => dehomogenizedLift a.2 (modelToPatch a.2 x) i) := by
    by_cases hi : i = a.2.succ
    · subst i
      simpa [dehomogenizedLift] using
        (contDiff_const : ContDiff ℂ n (fun _ : AmbientModel => (1 : ℂ)))
    · simpa [dehomogenizedLift, hi] using hcoord ⟨i, hi⟩
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (contDiff_const : ContDiff ℂ n (fun _ : AmbientModel => c))
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f i hf => simpa only [map_mul, eval_X] using hf.mul (hl i)

theorem ambientDefiningFunction_contDiff (a : AmbientChartIndex) (n : ℕ∞ω) :
    ContDiff ℂ n (ambientDefiningFunction a) := ambientPolynomial_contDiff a n (chartPolynomial a.1)

/-- The homogeneous cubic on the chosen affine chart of the base projective line. -/
def homogeneousEquation (b : Bool) (h : ℂ) (v : Fibre) : ℂ :=
  if b then infinityEquation h v else finiteEquation h v

theorem eval_chartPolynomial (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ) :
    eval (dehomogenizedLift p u) (chartPolynomial b) = homogeneousEquation b (u (baseCoord p)) (fibreNormalized p u).val := by
  have h : dehomogenizedLift p u 0 = u (baseCoord p) := by
    have hp : (0 : Fin 6) ≠ p.succ := (baseCoord p).property
    simp [dehomogenizedLift, hp, baseCoord]
  cases b <;> simp [chartPolynomial, homogeneousEquation, finiteEquation, infinityEquation, fibreNormalized,
    scaledCubicEquation, scaledCubicInfinity, h]

theorem homogeneousEquation_smul (b : Bool) (h u : ℂ) (v : Fibre) :
    homogeneousEquation b h (u • v) = u ^ 3 * homogeneousEquation b h v := by
  cases b
  · exact finiteEquation_scaling h u v
  · exact infinityEquation_scaling h u v

private theorem homogeneousEquation_change (a b : Bool) (h : ℂ) (h₀ : a ≠ b → h ≠ 0) (v : Fibre) :
    homogeneousEquation b (changedBase a b h) (changedFibre a b h v) =
      (if a = b then 1 else h⁻¹) * homogeneousEquation a h v := by
  cases a <;> cases b
  · simp [changedBase, changedFibre]
  · exact fibreTransition_equation h (h₀ (by decide)) v
  · exact fibreTransition_equation_reverse h (h₀ (by decide)) v
  · simp [changedBase, changedFibre]

/-- The multiplier of the local defining function on the overlap of two charts. -/
def ambientDefiningFactor (a b : AmbientChartIndex) (x : AmbientModel) : ℂ :=
  let u := modelToPatch a.2 x
  let h := u (baseCoord a.2)
  let v := (fibreNormalized a.2 u).val
  let q := changedFibre a.1 b.1 h v b.2
  q⁻¹ ^ 3 * (if a.1 = b.1 then 1 else h⁻¹)

theorem ambientDefiningFactor_sameBase (b : Bool) (p q : Fin 5) (x : AmbientModel) :
    ambientDefiningFactor (b, p) (b, q) x = ((fibreNormalized p (modelToPatch p x)).val q)⁻¹ ^ 3 := by
  simp [ambientDefiningFactor, changedFibre]

theorem ambientDefiningFactor_infinityToFinite (p q : Fin 5) (x : AmbientModel) :
    ambientDefiningFactor (true, p) (false, q) x =
      (fibreChange ((modelToPatch p x) (baseCoord p)) (fibreNormalized p (modelToPatch p x)).val q)⁻¹ ^ 3 *
        ((modelToPatch p x) (baseCoord p))⁻¹ := by
  simp [ambientDefiningFactor, changedFibre]

/-- A homogeneous degree-three equation with the indicated change on the
base has the same transition factor in every normalized affine chart. -/
theorem ambientHomogeneousEquation_overlap (E : Bool → ℂ → Fibre → ℂ)
    (hScale : ∀ b h u v, E b h (u • v) = u ^ 3 * E b h v)
    (hChange : ∀ a b h, (a ≠ b → h ≠ 0) → ∀ v,
      E b (changedBase a b h) (changedFibre a b h v) = (if a = b then 1 else h⁻¹) * E a h v)
    (a b : AmbientChartIndex) (x : AmbientModel)
    (hx : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source) :
    let y := ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)) x
    let u := modelToPatch a.2 x
    let h := u (baseCoord a.2)
    let v := (fibreNormalized a.2 u).val
    let q := changedFibre a.1 b.1 h v b.2
    let c := q⁻¹ ^ 3 * (if a.1 = b.1 then 1 else h⁻¹)
    let w := modelToPatch b.2 y
    c ≠ 0 ∧ E b.1 (w (baseCoord b.2)) (fibreNormalized b.2 w).val = c * E a.1 h v := by
  dsimp only
  rw [OpenPartialHomeomorph.trans_apply, ambientAnalyticChart_symm_apply]
  let y := ambientAnalyticChart b (ambientChartParametrization a x)
  let u := modelToPatch a.2 x
  let w := modelToPatch b.2 y
  let h := u (baseCoord a.2)
  let v := (fibreNormalized a.2 u).val
  let V := changedFibre a.1 b.1 h v
  have e := chartOverlapParametrizations a b x hx
  obtain ⟨hdom, hbase, t, hfib⟩ := coordinates_of_chart_equality e
  have hnorm : (t : ℂ) * V b.2 = 1 := by
    have ht := congrFun hfib b.2
    simpa [fibreNormalized, dehomogenizedLift, V, v, h, u, w, Pi.smul_apply, Units.smul_def, smul_eq_mul]
      using ht.symm
  have hq : V b.2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hnorm
    exact zero_ne_one hnorm
  have ht : (t : ℂ) = (V b.2)⁻¹ := by
    apply (mul_left_inj' hq).mp
    rw [hnorm, inv_mul_cancel₀ hq]
  have hc : (if a.1 = b.1 then (1 : ℂ) else h⁻¹) ≠ 0 := by
    by_cases hab : a.1 = b.1
    · simp [hab]
    · simpa [hab] using inv_ne_zero (hdom hab)
  refine ⟨mul_ne_zero (pow_ne_zero _ (inv_ne_zero hq)) hc, ?_⟩
  have hfn : (fibreNormalized b.2 w).val = (t : ℂ) • V := hfib
  have hb' : w (baseCoord b.2) = changedBase a.1 b.1 h := hbase
  have hd' : a.1 ≠ b.1 → h ≠ 0 := hdom
  change E b.1 (w (baseCoord b.2)) (fibreNormalized b.2 w).val = ((V b.2)⁻¹ ^ 3 * _) * E a.1 h v
  rw [hb', hfn, hScale, hChange _ _ _ hd', ht, mul_assoc]

/-- Local equations of the compact witness differ by the cubic transition
factor on every overlap. -/
theorem ambientDefiningFunction_overlap (a b : AmbientChartIndex) (x : AmbientModel)
    (hx : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source) :
    let y := ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)) x
    let c := ambientDefiningFactor a b x
    c ≠ 0 ∧ ambientDefiningFunction b y = c * ambientDefiningFunction a x := by
  simpa only [ambientDefiningFactor, ambientDefiningFunction, eval_chartPolynomial] using
    ambientHomogeneousEquation_overlap homogeneousEquation homogeneousEquation_smul homogeneousEquation_change a b x hx

theorem ambientDefiningFactor_ne_zero (a b : AmbientChartIndex) (x : AmbientModel)
    (hx : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source) :
    ambientDefiningFactor a b x ≠ 0 :=
  (ambientDefiningFunction_overlap a b x hx).1

theorem ambientDefiningFunction_eq_mul_factor (a b : AmbientChartIndex) (x : AmbientModel)
    (hx : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source) :
    ambientDefiningFunction b (((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)) x) =
      ambientDefiningFactor a b x * ambientDefiningFunction a x :=
  (ambientDefiningFunction_overlap a b x hx).2

def cubicHomogeneousEquation (A : CubicCoefficients ℂ) (b : Bool) (h : ℂ) (v : Fibre) : ℂ :=
  if b then Mumford.CubicDivisorTransition.infinityEquation A h (v 0) (v 1) (v 2) (v 3) (v 4)
  else Mumford.CubicDivisorTransition.finiteEquation A h (v 0) (v 1) (v 2) (v 3) (v 4)

theorem cubicHomogeneousEquation_smul (A : CubicCoefficients ℂ) (b : Bool) (h u : ℂ) (v : Fibre) :
    cubicHomogeneousEquation A b h (u • v) = u ^ 3 * cubicHomogeneousEquation A b h v := by
  cases b <;> simp [cubicHomogeneousEquation, Mumford.CubicDivisorTransition.finiteEquation,
    Mumford.CubicDivisorTransition.infinityEquation, Mumford.CubicDivisorTransition.finiteLinear,
    Mumford.CubicDivisorTransition.infinityLinear, smul_eq_mul] <;> ring

private theorem cubicHomogeneousEquation_fromInfinity (A : CubicCoefficients ℂ) (h : ℂ) (hh : h ≠ 0)
    (v : Fibre) : cubicHomogeneousEquation A false h⁻¹ (fibreChange h v) = h⁻¹ * cubicHomogeneousEquation A true h v := by
  apply mul_left_cancel₀ hh
  rw [← mul_assoc, mul_inv_cancel₀ hh, one_mul]
  have he := Mumford.CubicDivisorTransition.equation_transition A (Units.mk0 h hh) (v 0) (v 1) (v 2) (v 3) (v 4)
  simpa [cubicHomogeneousEquation, fibreChange, div_eq_mul_inv, mul_comm (v 4)] using he

private theorem cubicHomogeneousEquation_change (A : CubicCoefficients ℂ) (a b : Bool) (h : ℂ)
    (h₀ : a ≠ b → h ≠ 0) (v : Fibre) :
    cubicHomogeneousEquation A b (changedBase a b h) (changedFibre a b h v) =
      (if a = b then 1 else h⁻¹) * cubicHomogeneousEquation A a h v := by
  cases a <;> cases b
  · simp [changedBase, changedFibre]
  · have hh := h₀ (by decide)
    have he := cubicHomogeneousEquation_fromInfinity A h⁻¹ (inv_ne_zero hh) (fibreChange h v)
    rw [inv_inv, fibreChange_inv h hh] at he
    simp only [changedBase, changedFibre, Bool.false_eq_true, ↓reduceIte]
    rw [he, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
  · exact cubicHomogeneousEquation_fromInfinity A h (h₀ (by decide)) v
  · simp [changedBase, changedFibre]

def cubicAnalyticChartPolynomial (A : CubicCoefficients ℂ) (b : Bool) : MvPolynomial (Fin 6) ℂ :=
  if b then Mumford.CubicDivisorTransition.infinityEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
  else Mumford.CubicDivisorTransition.finiteEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)

/-- The actual cubic with arbitrary coefficients in the same compact
projective-bundle charts as the witness. -/
def cubicAnalyticEquation (A : CubicCoefficients ℂ) (a : AmbientChartIndex) (x : AmbientModel) : ℂ :=
  eval (dehomogenizedLift a.2 (modelToPatch a.2 x)) (cubicAnalyticChartPolynomial A a.1)

theorem cubicAnalyticEquation_contDiff (A : CubicCoefficients ℂ) (a : AmbientChartIndex) (n : ℕ∞ω) :
    ContDiff ℂ n (cubicAnalyticEquation A a) := ambientPolynomial_contDiff a n (cubicAnalyticChartPolynomial A a.1)

theorem cubicAnalyticEquation_eq_homogeneous (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5)
    (x : AmbientModel) : cubicAnalyticEquation A (b,p) x =
      cubicHomogeneousEquation A b ((modelToPatch p x) (baseCoord p)) (fibreNormalized p (modelToPatch p x)).val := by
  let e := eval (dehomogenizedLift p (modelToPatch p x))
  have he : (A.map C).map e = A := by
    cases A
    simp [CubicCoefficients.map, Mumford.CubicDivisorTransition.LinearCoefficients.map, e]
  have h : dehomogenizedLift p (modelToPatch p x) 0 = modelToPatch p x (baseCoord p) := by
    have hp : (0 : Fin 6) ≠ p.succ := (baseCoord p).property
    simp [dehomogenizedLift, hp, baseCoord]
  cases b
  · change e (Mumford.CubicDivisorTransition.finiteEquation _ _ _ _ _ _ _) = _
    rw [Mumford.CubicDivisorTransition.map_finiteEquation, he]
    simp [cubicHomogeneousEquation, e, h, fibreNormalized]
  · change e (Mumford.CubicDivisorTransition.infinityEquation _ _ _ _ _ _ _) = _
    rw [Mumford.CubicDivisorTransition.map_infinityEquation, he]
    simp [cubicHomogeneousEquation, e, h, fibreNormalized]

theorem cubicAnalyticEquation_overlap (A : CubicCoefficients ℂ) (a b : AmbientChartIndex) (x : AmbientModel)
    (hx : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source) :
    cubicAnalyticEquation A b (((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)) x) =
      ambientDefiningFactor a b x * cubicAnalyticEquation A a x := by
  rcases a with ⟨ab,ap⟩
  rcases b with ⟨bb,bp⟩
  rw [cubicAnalyticEquation_eq_homogeneous, cubicAnalyticEquation_eq_homogeneous]
  exact (ambientHomogeneousEquation_overlap (cubicHomogeneousEquation A) (cubicHomogeneousEquation_smul A)
    (cubicHomogeneousEquation_change A) (ab,ap) (bb,bp) x hx).2

/-- The closed cubic subset of the compact ambient analytic manifold for any
member of the coefficient family. -/
def cubicAnalyticLocus (A : CubicCoefficients ℂ) : Set CompactAmbient :=
  {z | ∀ a, z ∈ (ambientAnalyticChart a).source → cubicAnalyticEquation A a (ambientAnalyticChart a z) = 0}

theorem cubicAnalyticLocus_chart (A : CubicCoefficients ℂ) (a : AmbientChartIndex) (x : AmbientModel) :
    ambientChartParametrization a x ∈ cubicAnalyticLocus A ↔ cubicAnalyticEquation A a x = 0 := by
  have ht : x ∈ (ambientAnalyticChart a).target := by rw [ambientAnalyticChart_target]; trivial
  have hs : ambientChartParametrization a x ∈ (ambientAnalyticChart a).source := by
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).map_target ht
  have ha : ambientAnalyticChart a (ambientChartParametrization a x) = x := by
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).right_inv ht
  constructor
  · intro h
    simpa only [ha] using h a hs
  · intro h b hb
    have hx : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨ht, ?_⟩
      rwa [Set.mem_preimage, ambientAnalyticChart_symm_apply]
    change cubicAnalyticEquation A b (ambientAnalyticChart b (ambientChartParametrization a x)) = 0
    rw [← ambientAnalyticChart_symm_apply a, ← OpenPartialHomeomorph.trans_apply]
    rw [cubicAnalyticEquation_overlap A a b x hx, h, mul_zero]

theorem isClosed_cubicAnalyticLocus (A : CubicCoefficients ℂ) : IsClosed (cubicAnalyticLocus A) := by
  rw [← isOpen_compl_iff]
  have he : (cubicAnalyticLocus A)ᶜ = ⋃ a, ambientChartParametrization a ''
      {x | cubicAnalyticEquation A a x ≠ 0} := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover z
      rw [ambientAnalyticChart_source] at ha
      obtain ⟨x, rfl⟩ := ha
      exact mem_iUnion.mpr ⟨a,x,mt (cubicAnalyticLocus_chart A a x).mpr hz,rfl⟩
    · intro hz
      obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp hz
      exact mt (cubicAnalyticLocus_chart A a x).mp hx
  rw [he]
  apply isOpen_iUnion
  intro a
  apply (ambientChartParametrization_isOpenEmbedding a).isOpenMap
  exact isOpen_ne_fun (cubicAnalyticEquation_contDiff A a 0).continuous continuous_const

theorem ambientDefiningFactor_contDiffOn (a b : AmbientChartIndex) (n : ℕ∞ω) :
    ContDiffOn ℂ n (ambientDefiningFactor a b) (((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source) := by
  let S := ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source
  let T := normalizedTransitionDomain a.1 b.1 a.2 b.2
  let q (x : AmbientModel) := changedFibre a.1 b.1 (modelToPatch a.2 x (baseCoord a.2))
    (fibreNormalized a.2 (modelToPatch a.2 x)).val b.2
  let h (x : AmbientModel) := modelToPatch a.2 x (baseCoord a.2)
  have hT : MapsTo (modelToPatch a.2) S T := by
    intro x hx
    have hEq := chartOverlapParametrizations a b x hx
    obtain ⟨hb, hq, _⟩ := normalizedTransition_of_chart_equality hEq
    exact ⟨hb, hq⟩
  have hQ : ContDiffOn ℂ n q S :=
    (changedFibre_contDiffOn a.1 b.1 a.2 n T (fun _ hx => hx.1) b.2).comp
      (modelToPatch a.2).contDiff.contDiffOn hT
  have hQ' : ContDiffOn ℂ n (fun x => (q x)⁻¹ ^ 3) S :=
    (hQ.inv (fun x hx => (hT hx).2)).pow 3
  have hH : ContDiffOn ℂ n (fun x => if a.1 = b.1 then (1 : ℂ) else (h x)⁻¹) S := by
    by_cases hab : a.1 = b.1
    · simp only [ite_eq_left hab]
      exact contDiffOn_const
    · simp only [ite_eq_right hab]
      have hc : ContDiff ℂ n h := modelToPatch_coordinate_contDiff a.2 (baseCoord a.2) n
      exact hc.contDiffOn.inv fun x hx => (hT hx).1 hab
  exact hQ'.mul hH

private theorem ambientDefiningFunction_one_ne_zero (a : AmbientChartIndex) :
    ambientDefiningFunction a (fun _ => 1) ≠ 0 := by
  have h : dehomogenizedLift a.2 (modelToPatch a.2 (fun _ => 1)) = (fun _ => 1) := by
    funext i
    by_cases hi : i = a.2.succ <;> simp [dehomogenizedLift, modelToPatch, hi]
  rw [ambientDefiningFunction, h]
  rcases a with ⟨b, p⟩
  cases b <;> norm_num [chartPolynomial, scaledCubicEquation, scaledCubicInfinity, MvPolynomial.eval_X]

theorem ambientDefiningFunction_nonzero_dense (a : AmbientChartIndex) :
    Dense {x : AmbientModel | ambientDefiningFunction a x ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x, hx⟩
  by_contra hEmpty
  have hzero : ∀ y ∈ U, ambientDefiningFunction a y = 0 := by
    intro y hy
    by_contra hn
    exact hEmpty ⟨y, hy, hn⟩
  have hE : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have hZ : ambientDefiningFunction a =ᶠ[𝓝 x] (fun _ => 0) :=
    hE.mono (fun _ hy => hzero _ hy)
  have hA : AnalyticOnNhd ℂ (ambientDefiningFunction a) univ :=
    (ambientDefiningFunction_contDiff a ω).analyticOnNhd
  have he := hA.eq_of_eventuallyEq analyticOnNhd_const hZ
  exact ambientDefiningFunction_one_ne_zero a (congrFun he (fun _ => 1))

theorem ambientComplement_dense : Dense (ambientComplement : Set ambientTop) := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨z, hz⟩
  obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover z
  rw [ambientAnalyticChart_source] at ha
  obtain ⟨x, rfl⟩ := ha
  have ho : IsOpen (ambientChartParametrization a ⁻¹' U) :=
    hU.preimage (ambientChartParametrization_isOpenEmbedding a).continuous
  obtain ⟨y, hy, hny⟩ := (ambientDefiningFunction_nonzero_dense a).inter_open_nonempty _ ho ⟨x, hz⟩
  refine ⟨ambientChartParametrization a y, hy, ?_⟩
  exact mt (ambientDefiningFunction_zero_iff a y).mpr hny

#print axioms compactAmbientChartedSpace
#print axioms compactAmbientIsManifold
#print axioms ambientDefiningFunction_zero_iff
#print axioms ambientDefiningFunction_contDiff
#print axioms ambientDefiningFunction_overlap
#print axioms ambientDefiningFactor_contDiffOn
#print axioms ambientComplement_dense

end

end MumfordUpstream.CubicAmbientTopology
