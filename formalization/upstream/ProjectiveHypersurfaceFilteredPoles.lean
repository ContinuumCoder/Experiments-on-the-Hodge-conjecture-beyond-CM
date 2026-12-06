import MumfordUpstream.FilteredHolomorphicBettiRealization
import MumfordUpstream.CubicWitnessNativeFilteredTerms

/-! Local holomorphic numerator descriptions of the fourth filtered
de Rham complex, on the actual charts of a compact hypersurface pair. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

abbrev Model := Fin 5 → ℂ

variable (X : TopCat.{0}) (O : Opens X)
  [ChartedSpace Model X] [IsManifold 𝓘(ℂ, Model) ∞ X]

/-- A cover by holomorphic affine coordinates equipped with actual
defining equations. The ambient complement is the nonzero locus
of those equations on each chart. -/
structure DivisorAtlas where
  Index : Type
  chart : Index → Model → X
  chartOpen (a : Index) : Topology.IsOpenEmbedding (chart a)
  chartHolomorphic (a : Index) : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ (chart a)
  equation : Index → Model → ℂ
  equationHolomorphic (a : Index) : ContDiff ℂ ∞ (equation a)
  equationComplement (a : Index) (x : Model) : equation a x ≠ 0 ↔ chart a x ∈ O
  covers (q : X) : ∃ a : Index, q ∈ Set.range (chart a)

variable {X O}

private def chartPreimage (A : DivisorAtlas X O) (a : A.Index) (W : Opens X) : Opens Model :=
  ⟨A.chart a ⁻¹' (W : Set X), W.isOpen.preimage (A.chartOpen a).continuous⟩

private def chartComplement (A : DivisorAtlas X O) (a : A.Index) : Opens Model :=
  ⟨{x | A.equation a x ≠ 0},
    (isClosed_eq (A.equationHolomorphic a).continuous continuous_const).isOpen_compl⟩

private def chartOnComplement (A : DivisorAtlas X O) (a : A.Index) (W : Opens X)
    (V : Opens Model) (hV : V ≤ chartPreimage A a W) :
    ↥(V ⊓ chartComplement A a) → ↥(W ⊓ O) :=
  fun x => ⟨A.chart a x.val, hV x.property.1, (A.equationComplement a x.val).mp x.property.2⟩

private theorem chartOnComplement_holomorphic
    (A : DivisorAtlas X O) (a : A.Index) (W : Opens X) (V : Opens Model)
    (hV : V ≤ chartPreimage A a W) :
    ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ (chartOnComplement A a W V hV) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (A.chartHolomorphic a).comp contMDiff_subtype_val

private def reciprocal (A : DivisorAtlas X O) (a : A.Index) :
    C^∞⟮𝓘(ℂ, Model), ↥(chartComplement A a); 𝓘(ℂ), ℂ⟯ := by
  refine ⟨fun x => (A.equation a x.val)⁻¹, ?_⟩
  have h : ContDiffOn ℂ ∞ (fun x => (A.equation a x)⁻¹) (chartComplement A a : Set Model) :=
    (A.equationHolomorphic a).contDiffOn.inv (fun _ hx => hx)
  intro x
  have hc := ((h x.val x.property).contDiffAt ((chartComplement A a).isOpen.mem_nhds x.property)).contMDiffAt
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℂ, Model)) (I' := 𝓘(ℂ)) (U := chartComplement A a)
    (f := fun y : Model => (A.equation a y)⁻¹) (x := x)).mpr hc

private def divideByEquation (A : DivisorAtlas X O) (a : A.Index) (p k : ℕ) (V : Opens Model) :
    Holomorphic.DeRhamComplex.forms Model V p →ₗ[ℂ]
      Holomorphic.DeRhamComplex.forms Model (↥(V ⊓ chartComplement A a)) p :=
  let r := (reciprocal A a).comp ⟨Opens.inclusion inf_le_right, contMDiff_inclusion inf_le_right⟩
  (Holomorphic.FunctionMultiplication.multiplyByHolomorphicFunction (r ^ k) p).comp
    (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion inf_le_left) (contMDiff_inclusion inf_le_left) p)

/-- The literal pole test on the affine divisor equations. At a
prescribed point the holomorphic numerator is required to vanish. -/
def PoleTest (A : DivisorAtlas X O) (p k : ℕ) (S : Set X) (W : Opens X)
    (form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p) : Prop :=
  ∀ a x, x ∈ chartPreimage A a W →
    ∃ (V : Opens Model) (hx : x ∈ V) (hV : V ≤ chartPreimage A a W)
      (η : Holomorphic.DeRhamComplex.forms Model V p),
      Holomorphic.HolomorphicPullback.pullback (chartOnComplement A a W V hV)
          (chartOnComplement_holomorphic A a W V hV) p form =
        divideByEquation A a p k V η ∧
      (A.chart a x ∈ S → Holomorphic.DeRhamComplex.inclusion Model V p η ⟨x, hx⟩ = 0)

open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology

section PoleTests

variable (A : DivisorAtlas X O)

private theorem restrict_chartPullback
    (a : A.Index) (p : ℕ) {W W' : Opens X} {V V' : Opens Model}
    (hW : W' ≤ W) (hV : V' ≤ V) (h : V ≤ chartPreimage A a W)
    (h' : V' ≤ chartPreimage A a W')
    (form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p) :
    Holomorphic.HolomorphicPullback.pullback (chartOnComplement A a W' V' h')
        (chartOnComplement_holomorphic A a W' V' h') p
        (holomorphicOpenRestriction (inf_le_inf_right O hW) p form) =
      holomorphicOpenRestriction (inf_le_inf_right (chartComplement A a) hV) p
        (Holomorphic.HolomorphicPullback.pullback (chartOnComplement A a W V h)
          (chartOnComplement_holomorphic A a W V h) p form) := by
  unfold holomorphicOpenRestriction
  rw [← Holomorphic.HolomorphicPullback.pullback_comp,← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

private theorem restrict_divideByEquation
    (a : A.Index) (p k : ℕ) {V V' : Opens Model} (h : V' ≤ V)
    (η : Holomorphic.DeRhamComplex.forms Model V p) :
    holomorphicOpenRestriction (inf_le_inf_right (chartComplement A a) h) p (divideByEquation A a p k V η) =
      divideByEquation A a p k V' (holomorphicOpenRestriction h p η) := by
  let C := chartComplement A a
  let j : ↥(V' ⊓ C) → ↥(V ⊓ C) := Opens.inclusion (inf_le_inf_right C h)
  let hj : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ j := contMDiff_inclusion _
  let r (U : Opens Model) := (reciprocal A a).comp
    (⟨Opens.inclusion (show U ⊓ C ≤ C from inf_le_right),contMDiff_inclusion inf_le_right⟩ :
      C^∞⟮𝓘(ℂ, Model), ↥(U ⊓ C); 𝓘(ℂ, Model), C⟯)
  change Holomorphic.HolomorphicPullback.pullback j hj p
      ((r V ^ k) • holomorphicOpenRestriction inf_le_left p η) =
    (r V' ^ k) • holomorphicOpenRestriction inf_le_left p (holomorphicOpenRestriction h p η)
  rw [ManifoldHolomorphicModules.pullback_function_smul]
  have hr : (r V ^ k).comp ⟨j,hj⟩ = r V' ^ k := by ext x; rfl
  rw [hr]
  unfold holomorphicOpenRestriction
  rw [← Holomorphic.HolomorphicPullback.pullback_comp,← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

/-- The pointwise pole condition is preserved by restriction of ambient opens. -/
theorem PoleTest.restrict {p k : ℕ} {S : Set X} {W W' : Opens X} (hW : W' ≤ W)
    {form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p} (h : PoleTest A p k S W form) :
    PoleTest A p k S W' (holomorphicOpenRestriction (inf_le_inf_right O hW) p form) := by
  intro a x hx
  obtain ⟨V,hxV,hV,η,hη,hm⟩ := h a x (hW hx)
  let U := V ⊓ chartPreimage A a W'
  let hUV : U ≤ V := inf_le_left
  let hU : U ≤ chartPreimage A a W' := inf_le_right
  let hxU : x ∈ U := ⟨hxV,hx⟩
  refine ⟨U,hxU,hU,holomorphicOpenRestriction hUV p η,?_,?_⟩
  · rw [restrict_chartPullback A a p hW hUV hV hU,hη,restrict_divideByEquation]
  · intro hxS
    exact (holomorphicOpenRestriction_eq_zero_at_iff hUV η ⟨x,hxU⟩).mpr (hm hxS)

/-- Complement forms satisfying the numerator condition are a submodule. -/
def poleSubmodule (p k : ℕ) (S : Set X) (W : Opens X) :
    Submodule ℂ (Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p) where
  carrier := {form | PoleTest A p k S W form}
  zero_mem' a x hx := ⟨chartPreimage A a W,hx,le_rfl,0,by simp,fun _ => by simp⟩
  smul_mem' c _ h a x hx := by
    obtain ⟨V,hxV,hV,η,hη,hm⟩ := h a x hx
    refine ⟨V,hxV,hV,c • η,?_,?_⟩
    · simp only [map_smul,hη]
    · intro hxS
      rw [map_smul]
      change c • Holomorphic.DeRhamComplex.inclusion Model V p η ⟨x,hxV⟩ = 0
      rw [hm hxS]
      let T := OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm Model V p
      have hz : c • (0 : T) = 0 := smul_zero c
      exact congrArg (fun w : T => w ⟨x,hxV⟩) hz
  add_mem' {f g} hf hg a x hx := by
    obtain ⟨V,hxV,hV,η,hη,hm⟩ := hf a x hx
    obtain ⟨V',hxV',hV',ξ,hξ,hn⟩ := hg a x hx
    let U := V ⊓ V'
    let hxU : x ∈ U := ⟨hxV,hxV'⟩
    let hU : U ≤ chartPreimage A a W := inf_le_left.trans hV
    let hUV : U ≤ V := inf_le_left
    let hUV' : U ≤ V' := inf_le_right
    refine ⟨U,hxU,hU,holomorphicOpenRestriction hUV p η + holomorphicOpenRestriction hUV' p ξ,?_,?_⟩
    · have hres (T : Opens Model) (hT : U ≤ T) (hTW : T ≤ chartPreimage A a W)
          (form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p)
          (β : Holomorphic.DeRhamComplex.forms Model T p)
          (he : Holomorphic.HolomorphicPullback.pullback (chartOnComplement A a W T hTW)
            (chartOnComplement_holomorphic A a W T hTW) p form = divideByEquation A a p k T β) :
          Holomorphic.HolomorphicPullback.pullback (chartOnComplement A a W U hU)
            (chartOnComplement_holomorphic A a W U hU) p form =
              divideByEquation A a p k U (holomorphicOpenRestriction hT p β) := by
        have h := restrict_chartPullback A a p (le_rfl : W ≤ W) hT hTW hU form
        rw [he,restrict_divideByEquation] at h
        have hId : holomorphicOpenRestriction (inf_le_inf_right O (le_rfl : W ≤ W)) p form = form :=
          Holomorphic.HolomorphicPullback.pullback_id p form
        rw [hId] at h
        exact h
      simpa only [map_add] using congrArg₂ (· + ·) (hres V hUV hV f η hη) (hres V' hUV' hV' g ξ hξ)
    · intro hxS
      rw [map_add]
      change Holomorphic.DeRhamComplex.inclusion Model U p (holomorphicOpenRestriction hUV p η) ⟨x,hxU⟩ +
        Holomorphic.DeRhamComplex.inclusion Model U p (holomorphicOpenRestriction hUV' p ξ) ⟨x,hxU⟩ = 0
      rw [(holomorphicOpenRestriction_eq_zero_at_iff hUV η ⟨x,hxU⟩).mpr (hm hxS),
        (holomorphicOpenRestriction_eq_zero_at_iff hUV' ξ ⟨x,hxU⟩).mpr (hn hxS),add_zero]

private theorem divideByEquation_eq_divideHolomorphicForm (a : A.Index) (p k : ℕ) (V : Opens Model) :
    divideByEquation A a p k V = divideHolomorphicForm (A.equation a) (A.equationHolomorphic a)
      (show V ⊓ chartComplement A a ≤ V from inf_le_left) (fun _ x => x.2) p k := rfl

/-- If the marks are critical zeros, exterior differentiation maps simple
poles into double poles with numerators vanishing at the marks. -/
theorem PoleTest.differential {S : Set X}
    (hCrit : ∀ a x, A.chart a x ∈ S → A.equation a x = 0 ∧ fderiv ℝ (A.equation a) x = 0)
    {W : Opens X} {p : ℕ} {form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p}
    (h : PoleTest A p 1 ∅ W form) :
    PoleTest A (p + 1) 2 S W (Holomorphic.DeRhamComplex.differential Model (↥(W ⊓ O)) p form) := by
  intro a x hx
  obtain ⟨V,hxV,hV,η,hη,-⟩ := h a x hx
  refine ⟨V,hxV,hV,poleDerivativeNumerator (A.equation a) (A.equationHolomorphic a) p V η,?_,?_⟩
  · rw [← Holomorphic.HolomorphicPullback.pullback_differential,hη,
      divideByEquation_eq_divideHolomorphicForm,divideByEquation_eq_divideHolomorphicForm]
    exact differential_divideHolomorphicForm _ _ _ _ _ _
  · intro hS
    have hc := hCrit a x hS
    exact poleDerivativeNumerator_eq_zero _ _ p η ⟨x,hxV⟩ hc.1 hc.2

/-- An open in the model obtained by restricting an ambient open to
the chosen divisor chart. -/
abbrev divisorChartPreimage (a : A.Index) (W : Opens X) := chartPreimage A a W

/-- The part of a divisor chart lying off the divisor. -/
abbrev divisorChartComplement (a : A.Index) := chartComplement A a

abbrev divisorChartPullback (a : A.Index) (W : Opens X) (V : Opens Model)
    (hV : V ≤ divisorChartPreimage A a W) (p : ℕ) :=
  Holomorphic.HolomorphicPullback.pullback (chartOnComplement A a W V hV)
      (chartOnComplement_holomorphic A a W V hV) p

abbrev divisorChartPole (a : A.Index) (p k : ℕ) (V : Opens Model) := divideByEquation A a p k V

abbrev divisorChartOnComplement (a : A.Index) (W : Opens X) (V : Opens Model)
    (hV : V ≤ divisorChartPreimage A a W) := chartOnComplement A a W V hV

theorem divisorChartOnComplement_holomorphic (a : A.Index) (W : Opens X) (V : Opens Model)
    (hV : V ≤ divisorChartPreimage A a W) :
    ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ (divisorChartOnComplement A a W V hV) :=
  chartOnComplement_holomorphic A a W V hV

theorem divisorChartPole_injective (a : A.Index)
    (hDense : Dense (divisorChartComplement A a : Set Model)) (p k : ℕ) (V : Opens Model) :
    Function.Injective (divisorChartPole A a p k V) := by
  change Function.Injective (divideByEquation A a p k V)
  rw [divideByEquation_eq_divideHolomorphicForm]
  have hD : Dense ((Subtype.val : V → Model) ⁻¹' ((V ⊓ chartComplement A a : Opens Model) : Set Model)) :=
    (hDense.preimage V.isOpen.isOpenMap_subtype_val).mono (fun x hx => ⟨x.property,hx⟩)
  exact divideHolomorphicForm_injective (A.equation a) (A.equationHolomorphic a)
    (show V ⊓ chartComplement A a ≤ V from inf_le_left) (fun _ x => x.2)
    hD p k

theorem divisorChartPullback_restrict (a : A.Index) (p : ℕ)
    {W W' : Opens X} {V V' : Opens Model}
    (hW : W' ≤ W) (hV : V' ≤ V) (h : V ≤ divisorChartPreimage A a W)
    (h' : V' ≤ divisorChartPreimage A a W')
    (form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p) :
    divisorChartPullback A a W' V' h' p (holomorphicOpenRestriction (inf_le_inf_right O hW) p form) =
      holomorphicOpenRestriction (inf_le_inf_right (divisorChartComplement A a) hV) p
        (divisorChartPullback A a W V h p form) :=
  restrict_chartPullback A a p hW hV h h' form

theorem divisorChartPole_restrict (a : A.Index) (p k : ℕ) {V V' : Opens Model} (h : V' ≤ V)
    (η : Holomorphic.DeRhamComplex.forms Model V p) :
    holomorphicOpenRestriction (inf_le_inf_right (divisorChartComplement A a) h) p (divisorChartPole A a p k V η) =
      divisorChartPole A a p k V' (holomorphicOpenRestriction h p η) :=
  restrict_divideByEquation A a p k h η

theorem divisorChartPole_eq_divideHolomorphicForm (a : A.Index) (p k : ℕ) (V : Opens Model) :
    divisorChartPole A a p k V = divideHolomorphicForm (A.equation a) (A.equationHolomorphic a)
      (show V ⊓ divisorChartComplement A a ≤ V from inf_le_left) (fun _ x => x.2) p k :=
  divideByEquation_eq_divideHolomorphicForm A a p k V

/-- The chart pullbacks of the same complement form agree across any
coordinate transition compatible with the ambient parametrizations. -/
theorem divisorChartPullback_eq_pullback_of_chartEq (a b : A.Index)
    {W : Opens X} {V V' : Opens Model} (h : V ≤ divisorChartPreimage A a W)
    (h' : V' ≤ divisorChartPreimage A b W)
    (g : ↥(V ⊓ divisorChartComplement A a) → ↥(V' ⊓ divisorChartComplement A b))
    (hg : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ g)
    (he : ∀ x, A.chart a x.val = A.chart b (g x).val)
    (p : ℕ) (form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p) :
    divisorChartPullback A a W V h p form =
      Holomorphic.HolomorphicPullback.pullback g hg p (divisorChartPullback A b W V' h' p form) := by
  dsimp only [divisorChartPullback]
  rw [← Holomorphic.HolomorphicPullback.pullback_comp]
  have hEq : chartOnComplement A a W V h = chartOnComplement A b W V' h' ∘ g := by
    funext x
    exact Subtype.ext (he x)
  have hp (f f' : ↥(V ⊓ divisorChartComplement A a) → ↥(W ⊓ O))
      (hf : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ f)
      (hf' : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ∞ f') (heq : f = f') :
      Holomorphic.HolomorphicPullback.pullback f hf p form = Holomorphic.HolomorphicPullback.pullback f' hf' p form := by
    subst f'
    rfl
  exact hp _ _ _ _ hEq

private abbrev chartForms (p : ℕ) (V : Opens Model) := Holomorphic.DeRhamComplex.forms Model V p

private theorem chartForms_ext (p : ℕ) {ι : Type} (U : ι → Opens Model)
    (V : Opens Model) (hV : iSup U = V) (hU : ∀ i, U i ≤ V) (η ξ : chartForms p V)
    (h : ∀ i, holomorphicOpenRestriction (hU i) p η = holomorphicOpenRestriction (hU i) p ξ) : η = ξ := by
  apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms V p).symm.injective
  apply Subtype.ext
  funext x
  have hx : x.val ∈ ⋃ i, (U i : Set Model) := by
    rw [← Opens.coe_iSup,hV]
    exact x.property
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  have he := congrArg (Holomorphic.CoefficientMem.formToHolomorphicCoefficients (U i) p) (h i)
  change Holomorphic.CoefficientMem.formToHolomorphicCoefficients (U i) p
      (holomorphicOpenRestriction (hU i) p η) =
    Holomorphic.CoefficientMem.formToHolomorphicCoefficients (U i) p
      (holomorphicOpenRestriction (hU i) p ξ) at he
  unfold holomorphicOpenRestriction at he
  rw [Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback,
    Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback] at he
  exact congrArg (fun c : Holomorphic.CoefficientMem.holomorphicOpenCoefficients (U i) p => c.val ⟨x.val,hi⟩) he

/-- The pointwise pole test glues to a unique numerator on the full
preimage of each ambient open in a divisor chart. -/
theorem PoleTest.chartNumerator (a : A.Index) (hDense : Dense (divisorChartComplement A a : Set Model))
    {p k : ℕ} {S : Set X} {W : Opens X} {form : Holomorphic.DeRhamComplex.forms Model (↥(W ⊓ O)) p}
    (h : PoleTest A p k S W form) :
    ∃! η : chartForms p (divisorChartPreimage A a W),
      divisorChartPullback A a W (divisorChartPreimage A a W) le_rfl p form =
        divisorChartPole A a p k (divisorChartPreimage A a W) η ∧
      ∀ x : divisorChartPreimage A a W, A.chart a x.val ∈ S →
        Holomorphic.DeRhamComplex.inclusion Model (divisorChartPreimage A a W) p η x = 0 := by
  classical
  let V := divisorChartPreimage A a W
  choose U hx hUV η hη hvan using fun x : V => h a x.val x.property
  have hi : iSup U = V := by
    apply le_antisymm (iSup_le hUV)
    intro x hxV
    exact (le_iSup U (⟨x,hxV⟩ : V)) (hx ⟨x,hxV⟩)
  have hcomp (x y : V) : holomorphicOpenRestriction (V := U x) (U := U x ⊓ U y) inf_le_left p (η x) =
      holomorphicOpenRestriction (V := U y) (U := U x ⊓ U y) inf_le_right p (η y) := by
    apply divisorChartPole_injective A a hDense p k (U x ⊓ U y)
    have hx' := restrict_chartPullback A a p (le_rfl : W ≤ W) (V' := U x ⊓ U y) inf_le_left
      (hUV x) ((inf_le_left : U x ⊓ U y ≤ U x).trans (hUV x)) form
    have hy' := restrict_chartPullback A a p (le_rfl : W ≤ W) (V' := U x ⊓ U y) inf_le_right
      (hUV y) ((inf_le_right : U x ⊓ U y ≤ U y).trans (hUV y)) form
    rw [hη x,restrict_divideByEquation A a p k (V := U x) (V' := U x ⊓ U y) inf_le_left] at hx'
    rw [hη y,restrict_divideByEquation A a p k (V := U y) (V' := U x ⊓ U y) inf_le_right] at hy'
    exact hx'.symm.trans hy'
  have hglue : ∃ g : chartForms p V, ∀ x : V, holomorphicOpenRestriction (hUV x) p g = η x := by
    let E := Holomorphic.LocalDescent.existsUnique_holomorphicForm_glue Model Model p U η hcomp
    obtain ⟨g,hg,-⟩ := E
    have transfer (D : Opens Model) (hD : iSup U = D) (hUD : ∀ i, U i ≤ D) :
        ∃ g : chartForms p D, ∀ x : V, holomorphicOpenRestriction (hUD x) p g = η x := by
      subst D
      exact ⟨g,hg⟩
    exact transfer V hi hUV
  obtain ⟨g,hg⟩ := hglue
  have he : divisorChartPullback A a W V le_rfl p form = divisorChartPole A a p k V g := by
    let T (x : V) := U x ⊓ divisorChartComplement A a
    have hTV (x : V) : T x ≤ V ⊓ divisorChartComplement A a := inf_le_inf_right _ (hUV x)
    have hT : iSup T = V ⊓ divisorChartComplement A a := by
      apply le_antisymm (iSup_le hTV)
      intro x hxV
      exact (le_iSup T (⟨x,hxV.1⟩ : V)) ⟨hx ⟨x,hxV.1⟩,hxV.2⟩
    apply chartForms_ext p T _ hT hTV
    intro x
    have hRes := restrict_chartPullback A a p (le_rfl : W ≤ W) (hUV x) (le_rfl : V ≤ V) (hUV x) form
    have hId : holomorphicOpenRestriction (inf_le_inf_right O (le_rfl : W ≤ W)) p form = form :=
      Holomorphic.HolomorphicPullback.pullback_id p form
    rw [hId] at hRes
    change _ = holomorphicOpenRestriction (hTV x) p (divideByEquation A a p k V g)
    rw [restrict_divideByEquation A a p k (hUV x),hg x]
    exact hRes.symm.trans (hη x)
  refine ⟨g,⟨he,fun x hxS => ?_⟩,fun ξ hξ => ?_⟩
  · have hz := (holomorphicOpenRestriction_eq_zero_at_iff (hUV x) g ⟨x.val,hx x⟩).mp
    rw [hg x] at hz
    exact hz (hvan x hxS)
  · exact divisorChartPole_injective A a hDense p k V (hξ.1.symm.trans he)

end PoleTests

def compactWitnessDivisorAtlas : DivisorAtlas ambientTop ambientComplement where
  Index := AmbientChartIndex
  chart := ambientChartParametrization
  chartOpen := ambientChartParametrization_isOpenEmbedding
  chartHolomorphic := ambientChartParametrization_contMDiff
  equation := ambientDefiningFunction
  equationHolomorphic := fun a => ambientDefiningFunction_contDiff a ∞
  equationComplement := fun a x =>
    (not_congr (ambientDefiningFunction_zero_iff a x)).trans Iff.rfl
  covers q := by
    obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover q
    rw [ambientAnalyticChart_source] at ha
    exact ⟨a, ha⟩

/-- The general chartwise test is exactly the previously verified
test of the native holomorphic pole complex on the original witness. -/
theorem compactWitnessPoleTest_iff
    (p k : ℕ) (S : Set ambientTop) (W : Opens ambientTop)
    (form : HolomorphicFormsOnAmbientComplementOpen W p) :
    PoleTest compactWitnessDivisorAtlas p k S W form ↔ PoleNumeratorGermTest p k S W form := by
  constructor
  · intro h a x hx
    obtain ⟨V, h₀, hV, η, hη, hS⟩ := h a x hx
    let r : LocalPoleRepresentation a p k ∅ W form x :=
      ⟨V, h₀, hV, ⟨η, fun _ hz => False.elim hz⟩, hη⟩
    exact ⟨r, hS⟩
  · intro h a x hx
    obtain ⟨r, hr⟩ := h a x hx
    exact ⟨r.domain, r.point_mem, r.le_preimage, r.numerator.val, r.pullback_eq, hr⟩

#print axioms compactWitnessDivisorAtlas
#print axioms compactWitnessPoleTest_iff
#print axioms PoleTest.restrict
#print axioms poleSubmodule
#print axioms PoleTest.differential
#print axioms PoleTest.chartNumerator

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
