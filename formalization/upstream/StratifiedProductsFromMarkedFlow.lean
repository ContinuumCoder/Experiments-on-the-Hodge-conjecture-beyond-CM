import MumfordUpstream.CompactMarkedManifoldFlow
import MumfordUpstream.ComplexRectangleChart
import MumfordUpstream.StratifiedProductFromCoordinateTransport
import Mathlib.Analysis.Convex.Contractible

/-! Horizontal and vertical motions near a compact fibre give an
actual product of the marked hypersurface pairs. -/

namespace MumfordUpstream.StratifiedProductFiber

open Function Set CategoryTheory TopologicalSpace
open Mumford.Cubic
open scoped Manifold

noncomputable section

variable {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

set_option maxHeartbeats 3500000 in
/-- Reversible local motions in the two real coordinate directions
trivialize the marked fibre pair over a rectangle. -/
theorem exists_stratifiedProduct_of_reversibleLocalMotions
    {X S : TopCat.{0}} (f : X ⟶ S) (hp : IsProperMap f) (s : S)
    (V₀ : Opens S) (hs₀ : s ∈ V₀)
    (e : S → ℂ) (he : Topology.IsOpenEmbedding e)
    (mark : X → Option J) (g : X → M)
    (v w : (x : M) → TangentSpace I x)
    (A : MarkedLocalMotion (e ∘ f) mark g v 1)
    (B : MarkedLocalMotion (e ∘ f) mark g w Complex.I)
    (hRevA : ∀ (x y : A.source) {t : ℝ}, t ∈ Ioo (-A.time) A.time →
      y.val = A.motion x t → A.motion y (-t) = x.val)
    (hRevB : ∀ (x y : B.source) {t : ℝ}, t ∈ Ioo (-B.time) B.time →
      y.val = B.motion x t → B.motion y (-t) = x.val)
    (hA : f ⁻¹' {s} ⊆ A.source) (hB : f ⁻¹' {s} ⊆ B.source) :
    ∃ V : Opens S, s ∈ V ∧ V ≤ V₀ ∧ ContractibleSpace V ∧
      Nonempty (StratifiedProductChart f {x | mark x = none} s V) := by
  obtain ⟨U,hU,hs,hU'⟩ :=
    properMap_exists_preimage_subset f hp s (A.isOpen_source.inter B.isOpen_source)
      (fun x hx => ⟨hA hx,hB hx⟩)
  let T := min A.time B.time
  have hT : 0 < T := lt_min A.time_pos B.time_pos
  obtain ⟨δ,hδ,hδT,hδV⟩ :=
    exists_small_complexRectangle (he.isOpenMap _ (hU.inter V₀.isOpen))
      (mem_image_of_mem _ ⟨hs,hs₀⟩) hT
  let L := Ioo ((e s).re-δ) ((e s).re+δ)
  let K := Ioo ((e s).im-δ) ((e s).im+δ)
  let V : Opens S := ⟨{z : S | (e z).re ∈ L ∧ (e z).im ∈ K},
    (isOpen_Ioo.preimage (Complex.continuous_re.comp he.continuous)).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp he.continuous))⟩
  have hsV : s ∈ V := ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hVV : (V : Set S) ⊆ U ∩ (V₀ : Set S) := by
    intro z hz
    obtain ⟨x,hx,hex⟩ := hδV (show e z ∈ _ from hz)
    exact he.injective hex ▸ hx
  have hV : (V : Set S) ⊆ U := hVV.trans inter_subset_left
  let c : V ≃ₜ L × K := complexRectangleHomeomorph _ _ _ _ e he.isEmbedding
    (hδV.trans (image_subset_range _ _))
  have hContr : ContractibleSpace V := by
    let p := c ⟨s,hsV⟩
    let : ContractibleSpace L := (convex_Ioo _ _).contractibleSpace ⟨p.1.val,p.1.property⟩
    let : ContractibleSpace K := (convex_Ioo _ _).contractibleSpace ⟨p.2.val,p.2.property⟩
    exact c.contractibleSpace
  let Z := ↥(f ⁻¹' (V : Set S))
  let xA (x : Z) : A.source := ⟨x.val,(hU' (hV x.property)).1⟩
  let xB (x : Z) : B.source := ⟨x.val,(hU' (hV x.property)).2⟩
  have hxA : Continuous xA := continuous_subtype_val.subtype_mk _
  have hxB : Continuous xB := continuous_subtype_val.subtype_mk _
  let h (i : L) (x : Z) := i.val - (e (f x.val)).re
  let k (j : K) (x : Z) := j.val - (e (f x.val)).im
  have htA (i : L) (x : Z) : h i x ∈ Ioo (-A.time) A.time := by
    have hi := i.property
    have hx : (e (f x.val)).re ∈ L := x.property.1
    have hTA : T ≤ A.time := min_le_left _ _
    dsimp [h,L] at hi hx ⊢
    constructor <;> linarith [hi.1,hi.2,hx.1,hx.2]
  have htB (j : K) (x : Z) : k j x ∈ Ioo (-B.time) B.time := by
    have hj := j.property
    have hx : (e (f x.val)).im ∈ K := x.property.2
    have hTB : T ≤ B.time := min_le_right _ _
    dsimp [k,K] at hj hx ⊢
    constructor <;> linarith [hj.1,hj.2,hx.1,hx.2]
  have hBaseA (i : L) (x : Z) :
      e (f (A.motion (xA x) (h i x))) = ⟨i.val,(e (f x.val)).im⟩ := by
    have heq := A.base_motion (xA x) _ (htA i x)
    change e (f (A.motion (xA x) (h i x))) = e (f x.val) + (h i x) • (1 : ℂ) at heq
    rw [heq]
    exact Complex.ext (by simp [h]) (by simp)
  have hBaseB (j : K) (x : Z) :
      e (f (B.motion (xB x) (k j x))) = ⟨(e (f x.val)).re,j.val⟩ := by
    have heq := B.base_motion (xB x) _ (htB j x)
    change e (f (B.motion (xB x) (k j x))) = e (f x.val) + (k j x) • Complex.I at heq
    rw [heq]
    exact Complex.ext (by simp) (by simp [k])
  let F₀ (p : L × Z) : Z := ⟨A.motion (xA p.2) (h p.1 p.2),by
    change f (A.motion (xA p.2) (h p.1 p.2)) ∈ V
    change (e (f (A.motion (xA p.2) (h p.1 p.2)))).re ∈ L ∧
      (e (f (A.motion (xA p.2) (h p.1 p.2)))).im ∈ K
    rw [hBaseA]
    exact ⟨p.1.property,p.2.property.2⟩⟩
  let G₀ (p : K × Z) : Z := ⟨B.motion (xB p.2) (k p.1 p.2),by
    change (e (f (B.motion (xB p.2) (k p.1 p.2)))).re ∈ L ∧
      (e (f (B.motion (xB p.2) (k p.1 p.2)))).im ∈ K
    rw [hBaseB]
    exact ⟨p.2.property.1,p.1.property⟩⟩
  have hRe (P : Type) [TopologicalSpace P] (x : P → Z) (hx : Continuous x) :
      Continuous (fun p => (e (f (x p).val)).re) :=
    Complex.continuous_re.comp (he.continuous.comp (f.hom.continuous.comp (continuous_subtype_val.comp hx)))
  have hIm (P : Type) [TopologicalSpace P] (x : P → Z) (hx : Continuous x) :
      Continuous (fun p => (e (f (x p).val)).im) :=
    Complex.continuous_im.comp (he.continuous.comp (f.hom.continuous.comp (continuous_subtype_val.comp hx)))
  have hcF : Continuous F₀ := by
    apply Continuous.subtype_mk
    exact A.continuousOn_motion.comp_continuous
      ((hxA.comp continuous_snd).prodMk ((continuous_subtype_val.comp continuous_fst).sub
        (hRe _ _ continuous_snd))) (fun p => ⟨mem_univ _,htA p.1 p.2⟩)
  have hcG : Continuous G₀ := by
    apply Continuous.subtype_mk
    exact B.continuousOn_motion.comp_continuous
      ((hxB.comp continuous_snd).prodMk ((continuous_subtype_val.comp continuous_fst).sub
        (hIm _ _ continuous_snd))) (fun p => ⟨mem_univ _,htB p.1 p.2⟩)
  let F : C(L × Z,Z) := ⟨F₀,hcF⟩
  let G : C(K × Z,Z) := ⟨G₀,hcG⟩
  refine ⟨V,hsV,hVV.trans inter_subset_right,hContr,
    ⟨stratifiedProductChart_of_coordinateTransport f _ V hsV c F G ?_ ?_ ?_ ?_ ?_ ?_⟩⟩
  · intro i x
    apply Prod.ext <;> apply Subtype.ext
    · have heq := congrArg Complex.re (hBaseA i x)
      exact heq
    · have heq := congrArg Complex.im (hBaseA i x)
      exact heq
  · intro j x
    apply Prod.ext <;> apply Subtype.ext
    · have heq := congrArg Complex.re (hBaseB j x)
      exact heq
    · have heq := congrArg Complex.im (hBaseB j x)
      exact heq
  · intro i x
    apply Subtype.ext
    let j : L := ⟨(e (f x.val)).re,x.property.1⟩
    have htime : h j (F₀ (i,x)) = -(h i x) := by
      dsimp [h,j,F₀]
      rw [hBaseA]
      change (e (f x.val)).re - i.val = -(i.val - (e (f x.val)).re)
      ring
    change A.motion (xA (F₀ (i,x))) (h j (F₀ (i,x))) = x.val
    rw [htime]
    exact hRevA (xA x) (xA (F₀ (i,x))) (htA i x) rfl
  · intro j x
    apply Subtype.ext
    let i : K := ⟨(e (f x.val)).im,x.property.2⟩
    have htime : k i (G₀ (j,x)) = -(k j x) := by
      dsimp [k,i,G₀]
      rw [hBaseB]
      change (e (f x.val)).im - j.val = -(j.val - (e (f x.val)).im)
      ring
    change B.motion (xB (G₀ (j,x))) (k i (G₀ (j,x))) = x.val
    rw [htime]
    exact hRevB (xB x) (xB (G₀ (j,x))) (htB j x) rfl
  · intro i x
    change (mark (A.motion (xA x) (h i x)) = none) ↔ (mark x.val = none)
    rw [A.mark_motion _ _ (htA i x)]
  · intro j x
    change (mark (B.motion (xB x) (k j x)) = none) ↔ (mark x.val = none)
    rw [B.mark_motion _ _ (htB j x)]

theorem exists_stratifiedProduct_of_markedLocalMotions
    {X S : TopCat.{0}} (f : X ⟶ S) (hp : IsProperMap f) (s : S)
    (e : S → ℂ) (he : Topology.IsOpenEmbedding e)
    (mark : X → Option J) (g : X → M) (hg : Injective g)
    (hm : ∀ x y : X, mark x = mark y → mark x ≠ none → e (f x) = e (f y) → x = y)
    (v w : (x : M) → TangentSpace I x)
    (hv : ∀ x, mark x = none → CMDiffAt 1 (fun y ↦ (⟨y,v y⟩ : TangentBundle I M)) (g x))
    (hw : ∀ x, mark x = none → CMDiffAt 1 (fun y ↦ (⟨y,w y⟩ : TangentBundle I M)) (g x))
    (A : MarkedLocalMotion (e ∘ f) mark g v 1)
    (B : MarkedLocalMotion (e ∘ f) mark g w Complex.I)
    (hA : f ⁻¹' {s} ⊆ A.source) (hB : f ⁻¹' {s} ⊆ B.source) :
    ∃ V : Opens S, s ∈ V ∧
      Nonempty (StratifiedProductChart f {x | mark x = none} s V) := by
  obtain ⟨V,hs,_,_,h⟩ := exists_stratifiedProduct_of_reversibleLocalMotions f hp s ⊤
    (by trivial) e he mark g v w A B
    (MarkedLocalMotion.retrace (e ∘ f) mark g v 1 hg hm hv A)
    (MarkedLocalMotion.retrace (e ∘ f) mark g w Complex.I hg hm hw B) hA hB
  exact ⟨V,hs,h⟩

#print axioms exists_stratifiedProduct_of_reversibleLocalMotions
#print axioms exists_stratifiedProduct_of_markedLocalMotions

end
end MumfordUpstream.StratifiedProductFiber
