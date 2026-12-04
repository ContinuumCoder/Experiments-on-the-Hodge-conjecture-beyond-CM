import MumfordUpstream.GaussianAuxiliaryAffinePoints
import MumfordUpstream.GaussianBoundaryParameter
import MumfordUpstream.CyclicPeriodFiniteComplement

/-! The five actual compact curve factors on their marked open product. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry Polynomial Set Topology
open Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianBoundaryParameter
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev CompactUnmarkedSet (b : AuxiliaryCurve) : Set (schemeComplexPoints (compactOver b)) :=
  (schemeComplexPoints.map (compactProjectionOver b) ⁻¹' markedParameters b)ᶜ

abbrev FiniteUnmarkedPoint (b : AuxiliaryCurve) :=
  {q : FinitePoint b // finiteParameterPoint q.1.1 ∉ markedParameters b}

private def finiteUnmarkedInclusion (b : AuxiliaryCurve) (q : FiniteUnmarkedPoint b) :
    schemeComplexPoints (compactOver b) := finitePointInclusion b q.1

private theorem finiteUnmarkedInclusion_range (b : AuxiliaryCurve) :
    range (finiteUnmarkedInclusion b) = CompactUnmarkedSet b := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change schemeComplexPoints.map (compactProjectionOver b) (finitePointInclusion b z.1) ∉ markedParameters b
    rw [finitePointInclusion_projection]
    exact z.property
  · intro hx
    change schemeComplexPoints.map (compactProjectionOver b) x ∉ markedParameters b at hx
    have hn : schemeComplexPoints.map (compactProjectionOver b) x ≠ reciprocalParameterPoint 0 := by
      intro he
      apply hx
      rw [he]
      cases b <;> simp [markedParameters]
    obtain ⟨z, hz⟩ := exists_finitePoint_of_projection_ne_infinity b x hn
    have hmark : finiteParameterPoint z.1.1 ∉ markedParameters b := by
      rw [← finitePointInclusion_projection b z, hz]
      exact hx
    exact ⟨⟨z, hmark⟩, hz⟩

/-- The finite original equations give the entire unmarked open of each
native projective auxiliary curve, with its ordinary topology. -/
def compactUnmarkedHomeomorph (b : AuxiliaryCurve) : FiniteUnmarkedPoint b ≃ₜ CompactUnmarkedSet b :=
  (((finitePointInclusion_isOpenEmbedding b).isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).trans
    (Homeomorph.setCongr (finiteUnmarkedInclusion_range b))

private theorem finiteRoot_zero_parameter (z : FiniteUnmarkedPoint .E₀) : z.val.val.1 ≠ 0 := by
  intro h
  apply z.property
  rw [h]
  simp [markedParameters]

private theorem finiteRoot_gaussian_parameters (z : FiniteUnmarkedPoint .E_g) :
    z.val.val.1 ≠ 0 ∧ z.val.val.1 ≠ 1 := by
  constructor <;> intro h <;> apply z.property <;> rw [h] <;> simp [markedParameters]

private theorem e₀_equation (z : FinitePoint .E₀) : z.1.2 ^ 2 = z.1.1 ^ 3 + z.1.1 := by
  have h (t : ℂ) : (radicand .E₀).eval t = t ^ 3 + t := by
    rw [show radicand .E₀ = (X : ℂ[X]) * (X ^ 2 + 1) from rfl]
    simp only [eval_mul, eval_X, eval_add, eval_pow, eval_one]
    ring
  simpa only [coverDegree, h] using z.property

private theorem normalized_gaussian_equation (z : FinitePoint .E_g) : z.1.2 ^ 4 = z.1.1 * (z.1.1 - 1) := by
  have h (t : ℂ) : (radicand .E_g).eval t = t * (t - 1) := by
    rw [show radicand .E_g = (X : ℂ[X]) * (X - 1) from rfl]
    simp only [eval_mul, eval_X, eval_sub, eval_one]
  simpa only [coverDegree, h] using z.property

private theorem normalized_gaussian_root_ne_zero (z : FiniteUnmarkedPoint .E_g) : z.val.val.2 ≠ 0 := by
  intro h
  have hEq := normalized_gaussian_equation z.1
  rw [h, zero_pow (by decide : (4 : ℕ) ≠ 0)] at hEq
  exact (mul_ne_zero (finiteRoot_gaussian_parameters z).1
    (sub_ne_zero.mpr (finiteRoot_gaussian_parameters z).2)) hEq.symm

abbrev E₀Chart := {v : ℂ × ℂ // v.1 ≠ 0 ∧ v.2 ^ 2 = v.1 ^ 3 + v.1}
abbrev EgChart := {v : ℂ × ℂ // v.1 ≠ 0 ∧ v.1 ≠ 1 ∧ v.2 ^ 4 = v.1 ^ 3 * (v.1 - 1) ^ 3}

def e₀Coordinates (x : CompactUnmarkedSet .E₀) : E₀Chart :=
  let z := (compactUnmarkedHomeomorph .E₀).symm x
  ⟨z.1.1, finiteRoot_zero_parameter z, e₀_equation z.1⟩

theorem continuous_e₀Coordinates : Continuous e₀Coordinates := by
  exact ((continuous_subtype_val.comp continuous_subtype_val).comp
    (compactUnmarkedHomeomorph .E₀).symm.continuous).subtype_mk _

/-- The actual regular coordinate `z_g=s(s−1)/u` in the ordered open. -/
def finiteGaussianOriginalCoordinates (z : FiniteUnmarkedPoint .E_g) : EgChart :=
  let s := z.val.val.1
  let u := z.val.val.2
  ⟨(s, s * (s - 1) / u), (finiteRoot_gaussian_parameters z).1, (finiteRoot_gaussian_parameters z).2, by
    change (s * (s - 1) / u) ^ 4 = s ^ 3 * (s - 1) ^ 3
    have h : u ^ 4 = s * (s - 1) := normalized_gaussian_equation z.1
    rw [div_pow, h, pow_succ, mul_div_cancel_right₀ _
      (mul_ne_zero (finiteRoot_gaussian_parameters z).1 (sub_ne_zero.mpr (finiteRoot_gaussian_parameters z).2)), mul_pow]⟩

def gaussianCoordinates (x : CompactUnmarkedSet .E_g) : EgChart :=
  finiteGaussianOriginalCoordinates ((compactUnmarkedHomeomorph .E_g).symm x)

theorem continuous_gaussianCoordinates : Continuous gaussianCoordinates := by
  apply Continuous.comp _ (compactUnmarkedHomeomorph .E_g).symm.continuous
  have h : Continuous (fun z : FiniteUnmarkedPoint .E_g => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (h.fst.prodMk ((h.fst.mul (h.fst.sub continuous_const)).div h.snd normalized_gaussian_root_ne_zero)).subtype_mk _

/-- The unmarked open on the five specified proper curves. -/
abbrev CompactOrderedOpen (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  (Fin 3 → compactPeriodUnbranchedPointSet .gaussian p hp) × CompactUnmarkedSet .E₀ × CompactUnmarkedSet .E_g

def compactOrderedCoordinates (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (z : CompactOrderedOpen p hp) : OrderedOpen p :=
  ((fun i => (compactPeriodOpenCoordinateHomeomorph .gaussian p hp).symm (z.1 i)),
    e₀Coordinates z.2.1, gaussianCoordinates z.2.2)

theorem continuous_compactOrderedCoordinates (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Continuous (compactOrderedCoordinates p hp) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact (compactPeriodOpenCoordinateHomeomorph .gaussian p hp).symm.continuous.comp
      ((continuous_apply i).comp continuous_fst)
  · exact (continuous_e₀Coordinates.comp continuous_snd.fst).prodMk
      (continuous_gaussianCoordinates.comp continuous_snd.snd)

theorem e₀Coordinates_injective : Function.Injective e₀Coordinates := by
  intro x y h
  apply (compactUnmarkedHomeomorph .E₀).symm.injective
  exact Subtype.ext (Subtype.ext (congrArg (fun c : E₀Chart => c.val) h))

theorem gaussianCoordinates_injective : Function.Injective gaussianCoordinates := by
  intro x y h
  let e := compactUnmarkedHomeomorph .E_g
  let a := e.symm x
  let b := e.symm y
  have h₁ : a.val.val.1 = b.val.val.1 := congrArg (fun c : EgChart => c.val.1) h
  have h₂ : a.val.val.1 * (a.val.val.1 - 1) / a.val.val.2 =
      b.val.val.1 * (b.val.val.1 - 1) / b.val.val.2 :=
    congrArg (fun c : EgChart => c.val.2) h
  rw [← h₁] at h₂
  have ha := finiteRoot_gaussian_parameters a
  have hc : a.val.val.1 * (a.val.val.1 - 1) ≠ 0 :=
    mul_ne_zero ha.1 (sub_ne_zero.mpr ha.2)
  have h₃ := (div_eq_div_iff (normalized_gaussian_root_ne_zero a)
    (normalized_gaussian_root_ne_zero b)).mp h₂
  apply e.symm.injective
  exact Subtype.ext (Subtype.ext (Prod.ext h₁ (mul_left_cancel₀ hc h₃).symm))

theorem compactOrderedCoordinates_injective (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Function.Injective (compactOrderedCoordinates p hp) := by
  intro x y h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    apply (compactPeriodOpenCoordinateHomeomorph .gaussian p hp).symm.injective
    exact congrArg (fun w : OrderedOpen p => w.1 i) h
  · apply e₀Coordinates_injective
    exact congrArg (fun w : OrderedOpen p => w.2.1) h
  · apply gaussianCoordinates_injective
    exact congrArg (fun w : OrderedOpen p => w.2.2) h

/-- The parameter on the native unmarked product takes values away from
zero and infinity even after closing its graph within that open. -/
theorem closure_compactOrderedGraph_avoids_boundary
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    {Z : Set (CompactOrderedOpen p hp × ParameterLine)}
    (hZ : ∀ a ∈ Z, a.2 = chartParameter (compactOrderedCoordinates p hp a.1))
    {a : CompactOrderedOpen p hp × ParameterLine} (ha : a ∈ closure Z) :
    a.2 ≠ zeroParameter ∧ a.2 ≠ infinityParameter := by
  let : T2Space ParameterLine := ProjectiveCoordinateChanges.finiteDimensionalProjectivization_t2Space (Fin 2 → ℂ)
  have hClosed : IsClosed {a : CompactOrderedOpen p hp × ParameterLine |
      a.2 = chartParameter (compactOrderedCoordinates p hp a.1)} :=
    isClosed_eq continuous_snd (continuous_chartParameter.comp ((continuous_compactOrderedCoordinates p hp).comp continuous_fst))
  have hc := closure_minimal (fun a ha => hZ a ha) hClosed ha
  change a.2 = chartParameter (compactOrderedCoordinates p hp a.1) at hc
  rw [hc]
  exact chartParameter_ne_boundary _

abbrev CompactOrderedProduct (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  (Fin 3 → schemeComplexPoints (compactPeriodOver .gaussian p hp)) ×
    schemeComplexPoints (compactOver .E₀) × schemeComplexPoints (compactOver .E_g)

def compactOrderedInclusion (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (a : CompactOrderedOpen p hp) : CompactOrderedProduct p hp :=
  ((fun i => (a.1 i).val), a.2.1.val, a.2.2.val)

theorem compactOrderedInclusion_isOpenEmbedding (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    IsOpenEmbedding (compactOrderedInclusion p hp) := by
  have hAux (b : AuxiliaryCurve) : IsOpen (CompactUnmarkedSet b) := by
    let : T2Space (schemeComplexPoints (compactOver b)) := compactPoints_t2Space b
    exact (finite_auxiliaryMarks b).isClosed.isOpen_compl
  exact (IsOpenEmbedding.piMap fun _ : Fin 3 =>
    (compactPeriodUnbranchedPointSet_isOpen .gaussian p hp).isOpenEmbedding_subtypeVal).prodMap
      ((hAux .E₀).isOpenEmbedding_subtypeVal.prodMap (hAux .E_g).isOpenEmbedding_subtypeVal)

theorem compactOrderedInclusion_mem_range (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (z : CompactOrderedProduct p hp) : z ∈ range (compactOrderedInclusion p hp) ↔
      (∀ i, z.1 i ∈ compactPeriodUnbranchedPointSet .gaussian p hp) ∧
        z.2.1 ∈ CompactUnmarkedSet .E₀ ∧ z.2.2 ∈ CompactUnmarkedSet .E_g := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun i => (a.1 i).property, a.2.1.property, a.2.2.property⟩
  · rintro ⟨hC, h₀, hg⟩
    exact ⟨((fun i => ⟨z.1 i, hC i⟩), ⟨z.2.1, h₀⟩, ⟨z.2.2, hg⟩), rfl⟩

/-- The actual topological closure of the Gaussian parameter graph in the
product of the five native compact curves and the projective parameter line. -/
def compactGaussianParameterGraph (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Set (CompactOrderedProduct p hp × ParameterLine) :=
  closure (range fun a : CompactOrderedOpen p hp =>
    (compactOrderedInclusion p hp a, chartParameter (compactOrderedCoordinates p hp a)))

/-- The zero and infinity fibres of this full graph project into the union
of the marked inverse images in the product of the five curves. -/
theorem compactGaussianParameterGraph_boundary (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    {z : CompactOrderedProduct p hp} {b : ParameterLine}
    (hz : (z, b) ∈ compactGaussianParameterGraph p hp) (hb : b = zeroParameter ∨ b = infinityParameter) :
    (∃ i, z.1 i ∉ compactPeriodUnbranchedPointSet .gaussian p hp) ∨
      z.2.1 ∉ CompactUnmarkedSet .E₀ ∨ z.2.2 ∉ CompactUnmarkedSet .E_g := by
  classical
  by_contra h
  have hC (i : Fin 3) : z.1 i ∈ compactPeriodUnbranchedPointSet .gaussian p hp := by
    by_contra hi
    exact h (Or.inl ⟨i, hi⟩)
  have h₀ : z.2.1 ∈ CompactUnmarkedSet .E₀ := by
    by_contra hi
    exact h (Or.inr (Or.inl hi))
  have hg : z.2.2 ∈ CompactUnmarkedSet .E_g := by
    by_contra hi
    exact h (Or.inr (Or.inr hi))
  obtain ⟨a, rfl⟩ := (compactOrderedInclusion_mem_range p hp z).mpr ⟨hC, h₀, hg⟩
  let e := Prod.map (compactOrderedInclusion p hp) (id : ParameterLine → ParameterLine)
  let S := range fun x : CompactOrderedOpen p hp =>
    (compactOrderedInclusion p hp x, chartParameter (compactOrderedCoordinates p hp x))
  have he : IsOpenEmbedding e := (compactOrderedInclusion_isOpenEmbedding p hp).prodMap IsOpenEmbedding.id
  have hmem : (a, b) ∈ closure (e ⁻¹' S) := by
    rw [← he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous]
    exact hz
  have hEq (y : CompactOrderedOpen p hp × ParameterLine) (hy : y ∈ e ⁻¹' S) :
      y.2 = chartParameter (compactOrderedCoordinates p hp y.1) := by
    obtain ⟨x, hx⟩ := hy
    have h1 : x = y.1 := (compactOrderedInclusion_isOpenEmbedding p hp).injective
      (congrArg Prod.fst hx)
    have h2 := (congrArg Prod.snd hx).symm
    change y.2 = chartParameter (compactOrderedCoordinates p hp x) at h2
    simpa only [h1] using h2
  have hAway := closure_compactOrderedGraph_avoids_boundary p hp hEq hmem
  exact hb.elim hAway.1 hAway.2

#print axioms compactUnmarkedHomeomorph
#print axioms closure_compactOrderedGraph_avoids_boundary
#print axioms compactGaussianParameterGraph_boundary

end

end MumfordUpstream.GaussianAuxiliaryCurves
