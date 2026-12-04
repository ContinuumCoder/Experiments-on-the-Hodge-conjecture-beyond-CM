import Mumford.CubicProjectiveNormalForm
import MumfordUpstream.CubicAmbientTopology
import OAI.AlgebraicGeometry.CycleClass.Geometric.NormalChartPurity
import Mathlib.Analysis.Normed.Module.Connected

/-! # Relative rational purity on the regular compact witness -/

namespace MumfordUpstream.CubicRelativePurity

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Topology MvPolynomial
open Mumford.Cubic
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

private abbrev TangentCoordinates {ι : Type} (i : ι) := {j : ι // j ≠ i} → ℂ

private def centeredCoordinateSplit {ι : Type} [DecidableEq ι] (i : ι) (c : ι → ℂ) :
    (ι → ℂ) ≃ₜ TangentCoordinates i × ℂ where
  toFun y := (fun j => y j.val - c j.val, y i)
  invFun y j := if h : j = i then y.2 else y.1 ⟨j, h⟩ + c j
  left_inv y := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv y := by
    apply Prod.ext
    · funext j
      simp [j.property]
    · simp
  continuous_toFun := (continuous_pi fun _ => (continuous_apply _).sub continuous_const).prodMk (continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro j
    by_cases h : j = i <;> simp only [h, dite_true, dite_false]
    · exact continuous_snd
    · exact ((continuous_apply _).comp continuous_fst).add continuous_const

theorem relativeNormalPairOfChart_normal {M N ι : Type} [TopologicalSpace M] [TopologicalSpace N]
    [Fintype ι] [DecidableEq ι] (f : M → N) (a : M) (i : ι) (e : OpenPartialHomeomorph N (ι → ℂ))
    (hSource : f a ∈ e.source) (hNormal : e (f a) i = 0)
    (hRange : ∀ y ∈ e.source, y ∈ Set.range f ↔ e y i = 0) :
    ∃ P : ImmersionNormalPair (TangentCoordinates i) ℂ f a,
      P.ambientChart.source ⊆ e.source ∧ ∀ y, (P.ambientChart y).2 = e y i := by
  let s := centeredCoordinateSplit i (e (f a))
  let chart := e.trans s.toOpenPartialHomeomorph
  have hs : f a ∈ chart.source := ⟨hSource, Set.mem_univ _⟩
  have hcenter : chart (f a) = (0, 0) := by
    change s (e (f a)) = (0, 0)
    exact Prod.ext (funext fun _ => sub_self _) hNormal
  have ht : (0, 0) ∈ chart.target := hcenter ▸ chart.map_source hs
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp chart.open_target (0, 0) ht
  have hProduct : Metric.ball (0 : TangentCoordinates i) r ×ˢ Metric.ball (0 : ℂ) r ⊆ chart.target := by
    simpa only [ball_prod_same] using hrb
  have hRange' : ∀ y ∈ chart.symm '' (Metric.ball (0 : TangentCoordinates i) r ×ˢ Metric.ball (0 : ℂ) r),
      y ∈ Set.range f ↔ (chart y).2 = 0 := by
    rintro y ⟨z, hz, rfl⟩
    exact hRange _ (chart.map_target (hProduct hz)).1
  exact ⟨⟨r, hr, chart, hProduct, hs, hcenter, hRange'⟩, fun _ hy => hy.1, fun _ => rfl⟩

private theorem relativeNormalPairOfChart {M N ι : Type} [TopologicalSpace M] [TopologicalSpace N]
    [Fintype ι] [DecidableEq ι] (f : M → N) (a : M) (i : ι) (e : OpenPartialHomeomorph N (ι → ℂ))
    (hSource : f a ∈ e.source) (hNormal : e (f a) i = 0)
    (hRange : ∀ y ∈ e.source, y ∈ Set.range f ↔ e y i = 0) :
    Nonempty (ImmersionNormalPair (TangentCoordinates i) ℂ f a) := by
  obtain ⟨P, _⟩ := relativeNormalPairOfChart_normal f a i e hSource hNormal hRange
  exact ⟨P⟩

private theorem witnessAffineRelativeNormalPair (a : WitnessAffine) (ha : a ∉ witnessAffineSingularPoints) :
    ∃ i : Fin 5, Nonempty (ImmersionNormalPair (TangentCoordinates i) ℂ
      (Subtype.val : WitnessAffine → WitnessAffineCoordinates) a) := by
  obtain ⟨i, e, hSource, hNormal, hEquation⟩ := witnessAffineRegular_localNormalForm a ha
  refine ⟨i, relativeNormalPairOfChart _ a i e hSource hNormal ?_⟩
  intro y _
  constructor
  · rintro ⟨v, rfl⟩
    exact (hEquation v.val).mpr v.property
  · intro h
    exact ⟨⟨y, (hEquation y).mp h⟩, rfl⟩

abbrev witnessAffineRelativeCohomologyStalk (a : WitnessAffine) (n : ℕ) :=
  (relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) (TopCat.of WitnessAffineCoordinates)
    (Set.range (Subtype.val : WitnessAffine → WitnessAffineCoordinates))ᶜ n).stalk a.val

/-- The relative singular cohomology stalk is pure in degree two on the
regular finite affine witness chart. -/
theorem witnessAffineRelativeCohomologyStalk_isZero (a : WitnessAffine)
    (ha : a ∉ witnessAffineSingularPoints) (n : ℕ) (hn : n ≠ 2) :
    IsZero (witnessAffineRelativeCohomologyStalk a n) := by
  obtain ⟨i, ⟨P⟩⟩ := witnessAffineRelativeNormalPair a ha
  exact P.relativeCohomologyStalk_isZero n (by simpa using hn)

/-- The degree-two stalk is identified using a complex normal chart. -/
def witnessAffineRelativeCohomologyStalk_twoIso (a : WitnessAffine)
    (ha : a ∉ witnessAffineSingularPoints) :
    witnessAffineRelativeCohomologyStalk a 2 ≅ ModuleCat.of ℚ ℚ := by
  apply Classical.choice
  obtain ⟨i, ⟨P⟩⟩ := witnessAffineRelativeNormalPair a ha
  exact ⟨by simpa [witnessAffineRelativeCohomologyStalk] using P.rationalStalkTopCohomologyIso⟩

private def affineECoordinatesToChart : WitnessAffineCoordinates ≃ₜ FinitePatchAmbient :=
  (centeredCoordinateSplit 0 0).trans <| (Homeomorph.prodComm _ _).trans <|
    (Homeomorph.refl ℂ).prodCongr (ProjectiveCharts.projectiveAffineChart (0 : Fin 5)).symm

private def affineECoordinatesToAmbient (y : WitnessAffineCoordinates) : CompactAmbient :=
  finiteAmbientInclusion ((affineECoordinatesToChart y).1, (affineECoordinatesToChart y).2.val)

private theorem affineECoordinatesToAmbient_isOpenEmbedding : IsOpenEmbedding affineECoordinatesToAmbient :=
  finiteAmbientInclusion_isOpenEmbedding.comp <|
    IsOpenEmbedding.id.prodMap (ProjectiveCharts.isOpen_projectivePatch (0 : Fin 5)).isOpenEmbedding_subtypeVal |>.comp
      affineECoordinatesToChart.isOpenEmbedding

private def affineECoordinatesFibre (y : WitnessAffineCoordinates) : FibreNonzero :=
  ⟨![1, y 1, y 2, y 3, y 4], by intro h; have hz := congrFun h 0; simp at hz⟩

private theorem affineECoordinatesToAmbient_apply (y : WitnessAffineCoordinates) : affineECoordinatesToAmbient y =
    finiteAmbientInclusion (y 0, Projectivization.mk' ℂ (affineECoordinatesFibre y)) := by
  unfold affineECoordinatesToAmbient
  apply congrArg finiteAmbientInclusion
  apply Prod.ext
  · rfl
  · apply congrArg (Projectivization.mk' ℂ)
    apply Subtype.ext
    funext j
    fin_cases j <;> simp [centeredCoordinateSplit, affineECoordinatesFibre, dropNormalizedCoordinate]

private theorem affineECoordinatesToAmbient_mem_iff (y : WitnessAffineCoordinates) :
    affineECoordinatesToAmbient y ∈ Set.range witnessInclusion ↔ witnessAffineEquation y = 0 := by
  rw [affineECoordinatesToAmbient_apply]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨z, hz, _⟩ := finite_chart_of_ambient_eq hp
    have h : (y 0, Projectivization.mk' ℂ (affineECoordinatesFibre y)) ∈ finiteProjectiveLocus :=
      hz ▸ z.property
    exact (finiteProjectiveLocus_mk (y 0) (affineECoordinatesFibre y)).mp h
  · intro h
    refine ⟨finiteChartInclusion (affineWitnessToFiniteChart ⟨y, h⟩), ?_⟩
    exact witnessInclusion_finite (affineWitnessToFiniteChart ⟨y, h⟩)

private def compactPointOfAffine (a : WitnessAffine) : CompactWitness :=
  finiteChartInclusion (affineWitnessToFiniteChart a)

private theorem compactImagePointOfAffine (a : WitnessAffine) :
    witnessInclusion (compactPointOfAffine a) = affineECoordinatesToAmbient a.val :=
  (affineECoordinatesToAmbient_apply a.val).symm

private theorem compactRelativeNormalPairAtAffine (a : WitnessAffine) (ha : a ∉ witnessAffineSingularPoints) :
    ∃ i : Fin 5, Nonempty (ImmersionNormalPair (TangentCoordinates i) ℂ
      witnessInclusion (compactPointOfAffine a)) := by
  obtain ⟨i, e, hSource, hNormal, hEquation⟩ := witnessAffineRegular_localNormalForm a ha
  let g := affineECoordinatesToAmbient_isOpenEmbedding.toOpenPartialHomeomorph affineECoordinatesToAmbient
  let f := g.symm.trans e
  have haG : a.val ∈ g.source := by simp [g]
  have haInv : g.symm (witnessInclusion (compactPointOfAffine a)) = a.val := by
    rw [compactImagePointOfAffine]
    exact g.left_inv haG
  have haG' : witnessInclusion (compactPointOfAffine a) ∈ g.target := by
    rw [compactImagePointOfAffine]
    exact g.map_source haG
  have haF : witnessInclusion (compactPointOfAffine a) ∈ f.source := by
    refine ⟨haG', ?_⟩
    change g.symm (witnessInclusion (compactPointOfAffine a)) ∈ e.source
    rw [haInv]
    exact hSource
  have haN : f (witnessInclusion (compactPointOfAffine a)) i = 0 := by
    change e (g.symm (witnessInclusion (compactPointOfAffine a))) i = 0
    rw [haInv, hNormal]
  refine ⟨i, relativeNormalPairOfChart _ _ i f haF haN ?_⟩
  intro y hy
  change y ∈ Set.range witnessInclusion ↔ e (g.symm y) i = 0
  rw [hEquation]
  have hyInv : affineECoordinatesToAmbient (g.symm y) = y := g.right_inv hy.1
  exact (Iff.of_eq (congrArg (fun x => x ∈ Set.range witnessInclusion) hyInv).symm).trans
    (affineECoordinatesToAmbient_mem_iff (g.symm y))

abbrev compactWitnessRelativeCohomologyStalkAtAffine (a : WitnessAffine) (n : ℕ) :=
  (relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) ambientTop (Set.range witnessInclusion)ᶜ n).stalk
    (witnessInclusion (compactPointOfAffine a))

/-- Relative purity for the actual closed witness inside its compact ambient
space, at every regular point in the finite chart with `e = 1`. -/
theorem compactWitnessRelativeCohomologyStalkAtAffine_isZero (a : WitnessAffine)
    (ha : a ∉ witnessAffineSingularPoints) (n : ℕ) (hn : n ≠ 2) :
    IsZero (compactWitnessRelativeCohomologyStalkAtAffine a n) := by
  obtain ⟨i, ⟨P⟩⟩ := compactRelativeNormalPairAtAffine a ha
  exact P.relativeCohomologyStalk_isZero n (by simpa using hn)

def compactWitnessRelativeCohomologyStalkAtAffine_twoIso (a : WitnessAffine)
    (ha : a ∉ witnessAffineSingularPoints) :
    compactWitnessRelativeCohomologyStalkAtAffine a 2 ≅ ModuleCat.of ℚ ℚ := by
  apply Classical.choice
  obtain ⟨i, ⟨P⟩⟩ := compactRelativeNormalPairAtAffine a ha
  exact ⟨by simpa [compactWitnessRelativeCohomologyStalkAtAffine] using P.rationalStalkTopCohomologyIso⟩

/-- The cubic chart polynomial before choosing the nonzero fibre pivot. -/
def chartPolynomial (atInfinity : Bool) : MvPolynomial (Fin 6) ℂ :=
  if atInfinity then scaledCubicInfinity (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
  else scaledCubicEquation (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)

/-- The inclusion of the affine base chart selected by `atInfinity`. -/
def chartInclusion (atInfinity : Bool) : Ambient → CompactAmbient :=
  if atInfinity then infinityAmbientInclusion else finiteAmbientInclusion

theorem chartInclusion_isOpenEmbedding (atInfinity : Bool) : IsOpenEmbedding (chartInclusion atInfinity) := by
  cases atInfinity
  · exact finiteAmbientInclusion_isOpenEmbedding
  · exact infinityAmbientInclusion_isOpenEmbedding

/-- The homogeneous representative with fibre coordinate `p` equal to one. -/
def fibreNormalized (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) : FibreNonzero :=
  ⟨fun j => dehomogenizedLift p x j.succ, by
    intro h
    have hz := congrFun h p
    simp [dehomogenizedLift] at hz⟩

private theorem base_ne_pivot (p : Fin 5) : (0 : Fin 6) ≠ p.succ := by
  intro h
  have h' : 0 = p.val + 1 := congrArg Fin.val h
  omega

/-- The base coordinate is retained in every projective affine chart. -/
abbrev baseCoord (p : Fin 5) : ProjectivePatchIndex p := ⟨0, base_ne_pivot p⟩

private theorem dehomogenizedLift_base (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) :
    dehomogenizedLift p x 0 = x (baseCoord p) := by
  simp [dehomogenizedLift, base_ne_pivot]

private def splitProjectiveCoords (p : Fin 5) : (ProjectivePatchIndex p → ℂ) ≃ₜ
    ℂ × ({j : Fin 5 // j ≠ p} → ℂ) where
  toFun y := (y (baseCoord p), fun j => y ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩)
  invFun y j := Fin.cases (fun _ => y.1)
    (fun k hk => y.2 ⟨k, fun h => hk (congrArg Fin.succ h)⟩) j.val j.property
  left_inv y := by
    funext j
    obtain ⟨j, hj⟩ := j
    refine Fin.cases ?_ (fun j => ?_) j hj
    · intro; rfl
    · intro; rfl
  right_inv y := rfl
  continuous_toFun := (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro j
    obtain ⟨j, hj⟩ := j
    refine Fin.cases ?_ (fun j => ?_) j hj
    · intro; exact continuous_fst
    · intro; exact (continuous_apply _).comp continuous_snd

/-- The standard affine chart of the fibre over one affine base chart. -/
def projectivePatchMap (atInfinity : Bool) (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) :
    CompactAmbient := chartInclusion atInfinity (x (baseCoord p), Projectivization.mk' ℂ (fibreNormalized p x))

private def projectivePatchHomeomorph (p : Fin 5) :
    (ProjectivePatchIndex p → ℂ) ≃ₜ ℂ × {v : ProjectiveFibre // InPatch p v} :=
  (splitProjectiveCoords p).trans ((Homeomorph.refl ℂ).prodCongr (ProjectiveCharts.projectiveAffineChart p).symm)

private theorem projectivePatchHomeomorph_apply (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) :
    ((projectivePatchHomeomorph p x).1, (projectivePatchHomeomorph p x).2.val) =
      (x (baseCoord p), Projectivization.mk' ℂ (fibreNormalized p x)) := by
  refine Prod.ext rfl ?_
  apply congrArg (Projectivization.mk' ℂ)
  apply Subtype.ext
  funext j
  by_cases hj : j = p <;> simp [fibreNormalized, dehomogenizedLift, dropNormalizedCoordinate, hj]

theorem projectivePatchMap_isOpenEmbedding (atInfinity : Bool) (p : Fin 5) :
    IsOpenEmbedding (projectivePatchMap atInfinity p) := by
  let h := projectivePatchHomeomorph p
  let z : (ℂ × {v : ProjectiveFibre // InPatch p v}) → Ambient := Prod.map id Subtype.val
  have hz : IsOpenEmbedding z := IsOpenEmbedding.id.prodMap (ProjectiveCharts.isOpen_projectivePatch p).isOpenEmbedding_subtypeVal
  have hp : projectivePatchMap atInfinity p = chartInclusion atInfinity ∘ z ∘ h := by
    funext x
    exact congrArg (chartInclusion atInfinity) (projectivePatchHomeomorph_apply p x).symm
  rw [hp]
  exact (chartInclusion_isOpenEmbedding atInfinity).comp (hz.comp h.isOpenEmbedding)

theorem projectivePatchMap_mem_iff (atInfinity : Bool) (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) :
    projectivePatchMap atInfinity p x ∈ Set.range witnessInclusion ↔
      eval (dehomogenizedLift p x) (chartPolynomial atInfinity) = 0 := by
  let z : Ambient := (x (baseCoord p), Projectivization.mk' ℂ (fibreNormalized p x))
  let v := dehomogenizedLift p x
  let w := fibreNormalized p x
  cases atInfinity
  · have he₀ : eval v (chartPolynomial false) = finiteEquation (v 0) w.val := by
      simp only [chartPolynomial, Bool.false_eq_true, ite_false, finiteEquation, scaledCubicEquation,
        map_add, map_sub, map_mul, map_pow, eval_X, map_ofNat, map_neg]
      rfl
    have he : eval v (chartPolynomial false) = finiteEquation z.1 w.val :=
      he₀.trans (congrArg (fun h => finiteEquation h w.val) (dehomogenizedLift_base p x))
    change finiteAmbientInclusion z ∈ Set.range witnessInclusion ↔ eval v (chartPolynomial false) = 0
    rw [he]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨q, hq, _⟩ := finite_chart_of_ambient_eq hw
      exact (finiteProjectiveLocus_mk z.1 (fibreNormalized p x)).mp
        (show z ∈ finiteProjectiveLocus from hq ▸ q.property)
    · intro hz
      let q : FiniteChart := ⟨z, (finiteProjectiveLocus_mk z.1 (fibreNormalized p x)).mpr hz⟩
      exact ⟨finiteChartInclusion q, witnessInclusion_finite q⟩
  · have he₀ : eval v (chartPolynomial true) = infinityEquation (v 0) w.val := by
      simp only [chartPolynomial, ite_true, infinityEquation, scaledCubicInfinity,
        map_add, map_sub, map_mul, map_pow, eval_X, map_ofNat, map_neg, map_one]
      rfl
    have he : eval v (chartPolynomial true) = infinityEquation z.1 w.val :=
      he₀.trans (congrArg (fun h => infinityEquation h w.val) (dehomogenizedLift_base p x))
    change infinityAmbientInclusion z ∈ Set.range witnessInclusion ↔ eval v (chartPolynomial true) = 0
    rw [he]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨q, hq, _⟩ := infinity_chart_of_ambient_eq hw
      exact (infinityProjectiveLocus_mk z.1 (fibreNormalized p x)).mp
        (show z ∈ infinityProjectiveLocus from hq ▸ q.property)
    · intro hz
      let q : InfinityChart := ⟨z, (infinityProjectiveLocus_mk z.1 (fibreNormalized p x)).mpr hz⟩
      exact ⟨infinityChartInclusion q, witnessInclusion_infinity q⟩

theorem projectivePatchMap_lift (atInfinity : Bool) (z : Ambient) :
    ∃ p : Fin 5, ∃ x : ProjectivePatchIndex p → ℂ, projectivePatchMap atInfinity p x = chartInclusion atInfinity z := by
  obtain ⟨p, hp⟩ := exists_inPatch z.2
  let h := projectivePatchHomeomorph p
  let t : ℂ × {v : ProjectiveFibre // InPatch p v} := (z.1, ⟨z.2, hp⟩)
  refine ⟨p, h.symm t, ?_⟩
  let coerceAmbient (t : ℂ × {v : ProjectiveFibre // InPatch p v}) : Ambient := (t.1, t.2.val)
  have ht : coerceAmbient (h (h.symm t)) =
      (h.symm t (baseCoord p), Projectivization.mk' ℂ (fibreNormalized p (h.symm t))) :=
    projectivePatchHomeomorph_apply p (h.symm t)
  exact congrArg (chartInclusion atInfinity)
    (ht.symm.trans (congrArg coerceAmbient (h.apply_symm_apply t)))

private theorem chartPolynomialEuler (atInfinity : Bool) (v : Fin 6 → ℂ) :
    ∑ j : Fin 5, v j.succ * eval v (pderiv j.succ (chartPolynomial atInfinity)) =
      3 * eval v (chartPolynomial atInfinity) := by
  cases atInfinity
  · simpa [chartPolynomial, finitePartialDerivative, scaledCubicEquation] using finiteEquation_fibreEuler v
  · simpa [chartPolynomial, infinityPartialDerivative, scaledCubicInfinity] using infinityEquation_fibreEuler v

private theorem compactRelativeNormalPair_of_patch (a : CompactWitness) (atInfinity : Bool) (p : Fin 5)
    (x : ProjectivePatchIndex p → ℂ) (hx : projectivePatchMap atInfinity p x = witnessInclusion a)
    (hreg : ¬ ∀ j, eval (dehomogenizedLift p x) (pderiv j (chartPolynomial atInfinity)) = 0) :
    ∃ (i : ProjectivePatchIndex p) (N : ImmersionNormalPair (TangentCoordinates i) ℂ witnessInclusion a),
      ∀ y ∈ N.neighborhood, ∃ z, projectivePatchMap atInfinity p z = y ∧
        (N.ambientChart y).2 = eval (dehomogenizedLift p z) (chartPolynomial atInfinity) := by
  let P := chartPolynomial atInfinity
  have hzero : eval (dehomogenizedLift p x) P = 0 :=
    (projectivePatchMap_mem_iff atInfinity p x).mp ⟨a, hx.symm⟩
  have hEuler : ∑ j : Fin 5, dehomogenizedLift p x j.succ * eval (dehomogenizedLift p x) (pderiv j.succ P) = 0 :=
    (chartPolynomialEuler atInfinity (dehomogenizedLift p x)).trans (mul_eq_zero_of_right _ hzero)
  obtain ⟨i, e, he, hh⟩ := dehomogenizedPolynomial_localNormalForm p P x hEuler hreg
  let v := projectivePatchMap atInfinity p
  let g := (projectivePatchMap_isOpenEmbedding atInfinity p).toOpenPartialHomeomorph v
  let f := g.symm.trans e
  have hg : x ∈ g.source := by simp [g]
  have hBack : g.symm (witnessInclusion a) = x := hx ▸ g.left_inv hg
  have hPoint : witnessInclusion a ∈ g.target := hx ▸ g.map_source hg
  have hf : witnessInclusion a ∈ f.source := by
    refine ⟨hPoint, ?_⟩
    change g.symm (witnessInclusion a) ∈ e.source
    rwa [hBack]
  have hf₀ : f (witnessInclusion a) i = 0 := by
    change e (g.symm (witnessInclusion a)) i = 0
    rw [hBack, hh]
    exact hzero
  have hRange (y : CompactAmbient) (hy : y ∈ f.source) :
      y ∈ Set.range witnessInclusion ↔ f y i = 0 := by
    change y ∈ Set.range witnessInclusion ↔ e (g.symm y) i = 0
    rw [hh]
    have hInv : v (g.symm y) = y := g.right_inv hy.1
    exact (Iff.of_eq (congrArg (fun z => z ∈ Set.range witnessInclusion) hInv).symm).trans
      (projectivePatchMap_mem_iff atInfinity p (g.symm y))
  obtain ⟨N, hSource, hNormal⟩ := relativeNormalPairOfChart_normal _ _ i f hf hf₀ hRange
  refine ⟨i, N, fun y hy => ⟨g.symm y, g.right_inv (hSource (N.neighborhood_subset_source hy)).1, ?_⟩⟩
  exact (hNormal y).trans (hh (g.symm y))

private theorem liftedCoordinates_eq (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) (h : ℂ)
    (hb : x (baseCoord p) = h) :
    dehomogenizedLift p x = ![h, (fibreNormalized p x).val 0, (fibreNormalized p x).val 1,
      (fibreNormalized p x).val 2, (fibreNormalized p x).val 3, (fibreNormalized p x).val 4] := by
  funext j
  fin_cases j
  · exact (dehomogenizedLift_base p x).trans hb
  all_goals rfl

/-- At every regular point the actual affine cubic polynomial is the normal coordinate
on a centered complex normal neighborhood. -/
theorem compactRegularEquationNormalPair (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    ∃ (b : Bool) (p : Fin 5) (i : ProjectivePatchIndex p)
      (N : ImmersionNormalPair (TangentCoordinates i) ℂ witnessInclusion a),
      ∀ y ∈ N.neighborhood, ∃ z, projectivePatchMap b p z = y ∧
        (N.ambientChart y).2 = eval (dehomogenizedLift p z) (chartPolynomial b) := by
  have ha' := (mem_compactWitnessRegularOpen a).mp ha
  induction a using Quotient.inductionOn with
  | _ a =>
    rcases a with z | z
    · change finiteChartInclusion z ∉ compactWitnessJacobianPoints at ha'
      obtain ⟨p, x, hx⟩ := projectivePatchMap_lift false z.val
      have hMap : projectivePatchMap false p x = witnessInclusion (finiteChartInclusion z) :=
        hx.trans (witnessInclusion_finite z).symm
      have hz : (x (baseCoord p), Projectivization.mk' ℂ (fibreNormalized p x)) = z.val :=
        finiteAmbientInclusion_injective hx
      have hb := congrArg Prod.fst hz
      have hp := congrArg Prod.snd hz
      have hreg : ¬ ∀ j, eval (dehomogenizedLift p x) (pderiv j (chartPolynomial false)) = 0 := by
        intro H
        apply ha'
        refine Or.inl ⟨z, ⟨fibreNormalized p x, hp, ?_⟩, rfl⟩
        change FiniteJacobianVanishing ![z.val.1, (fibreNormalized p x).val 0, (fibreNormalized p x).val 1,
          (fibreNormalized p x).val 2, (fibreNormalized p x).val 3, (fibreNormalized p x).val 4]
        rw [← liftedCoordinates_eq p x z.val.1 hb]
        refine ⟨?_, H⟩
        simpa [chartPolynomial, scaledCubicEquation] using
          (projectivePatchMap_mem_iff false p x).mp ⟨finiteChartInclusion z, hMap.symm⟩
      obtain ⟨i, N, hN⟩ := compactRelativeNormalPair_of_patch _ false p x hMap hreg
      exact ⟨false, p, i, N, hN⟩
    · change infinityChartInclusion z ∉ compactWitnessJacobianPoints at ha'
      obtain ⟨p, x, hx⟩ := projectivePatchMap_lift true z.val
      have hMap : projectivePatchMap true p x = witnessInclusion (infinityChartInclusion z) :=
        hx.trans (witnessInclusion_infinity z).symm
      have hz : (x (baseCoord p), Projectivization.mk' ℂ (fibreNormalized p x)) = z.val :=
        infinityAmbientInclusion_injective hx
      have hb := congrArg Prod.fst hz
      have hp := congrArg Prod.snd hz
      have hreg : ¬ ∀ j, eval (dehomogenizedLift p x) (pderiv j (chartPolynomial true)) = 0 := by
        intro H
        apply ha'
        refine Or.inr ⟨z, ⟨fibreNormalized p x, hp, ?_⟩, rfl⟩
        change InfinityJacobianVanishing ![z.val.1, (fibreNormalized p x).val 0, (fibreNormalized p x).val 1,
          (fibreNormalized p x).val 2, (fibreNormalized p x).val 3, (fibreNormalized p x).val 4]
        rw [← liftedCoordinates_eq p x z.val.1 hb]
        refine ⟨?_, H⟩
        simpa [chartPolynomial, scaledCubicInfinity] using
          (projectivePatchMap_mem_iff true p x).mp ⟨infinityChartInclusion z, hMap.symm⟩
      obtain ⟨i, N, hN⟩ := compactRelativeNormalPair_of_patch _ true p x hMap hreg
      exact ⟨true, p, i, N, hN⟩

private theorem compactRegularNormalPair (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    ∃ E : Type, ∃ (_ : NormedAddCommGroup E), ∃ (_ : NormedSpace ℝ E),
      Nonempty (ImmersionNormalPair E ℂ witnessInclusion a) := by
  obtain ⟨_, _, i, N, _⟩ := compactRegularEquationNormalPair a ha
  exact ⟨TangentCoordinates i, inferInstance, inferInstance, ⟨N⟩⟩

abbrev compactWitnessRelativeCohomologyStalk (a : CompactWitness) (n : ℕ) :=
  (relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) ambientTop (Set.range witnessInclusion)ᶜ n).stalk (witnessInclusion a)

/-- The actual compact cubic has relative rational purity at every regular point. -/
theorem compactWitnessRelativeCohomologyStalk_isZero (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen)
    (n : ℕ) (hn : n ≠ 2) : IsZero (compactWitnessRelativeCohomologyStalk a n) := by
  obtain ⟨E, _, _, ⟨P⟩⟩ := compactRegularNormalPair a ha
  exact P.relativeCohomologyStalk_isZero n (by simpa using hn)

def compactWitnessRelativeCohomologyStalk_twoIso (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    compactWitnessRelativeCohomologyStalk a 2 ≅ ModuleCat.of ℚ ℚ := by
  apply Classical.choice
  obtain ⟨E, _, _, ⟨P⟩⟩ := compactRegularNormalPair a ha
  exact ⟨by simpa [compactWitnessRelativeCohomologyStalk] using P.rationalStalkTopCohomologyIso⟩

/-- Every open neighborhood in the ambient projective bundle contains a contractible
open neighborhood given by an actual projective coordinate chart. -/
theorem compactAmbient_contractibleOpenBasis (x : ambientTop) (V : Opens ambientTop)
    (hxV : x ∈ V) : ∃ (W : Opens ambientTop), x ∈ W ∧ ContractibleSpace W ∧ W ≤ V := by
  have hloc (atInfinity : Bool) (z : Ambient) (hz : chartInclusion atInfinity z = x) :
      ∃ (W : Opens ambientTop), x ∈ W ∧ ContractibleSpace W ∧ W ≤ V := by
    obtain ⟨p, y, hy⟩ := projectivePatchMap_lift atInfinity z
    let f := projectivePatchMap atInfinity p
    have hf := projectivePatchMap_isOpenEmbedding atInfinity p
    have hfy : f y = x := hy.trans hz
    have hyV : y ∈ f ⁻¹' (V : Set ambientTop) := by
      change f y ∈ V
      rwa [hfy]
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (V.isOpen.preimage hf.continuous) y hyV
    let B := Metric.ball y ε
    let g : B → ambientTop := f ∘ Subtype.val
    have hg : IsOpenEmbedding g := hf.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal
    let W : Opens ambientTop := ⟨range g, hg.isOpen_range⟩
    exact ⟨W, ⟨⟨y, Metric.mem_ball_self hε⟩, hfy⟩,
      hg.isEmbedding.toHomeomorph.contractibleSpace_iff.mp (Metric.contractibleSpace_ball hε),
      by rintro _ ⟨b, rfl⟩; exact hsub b.property⟩
  induction x using Quotient.inductionOn with
  | _ x =>
    rcases x with z | z
    · exact hloc false z rfl
    · exact hloc true z rfl

end

end MumfordUpstream.CubicRelativePurity
