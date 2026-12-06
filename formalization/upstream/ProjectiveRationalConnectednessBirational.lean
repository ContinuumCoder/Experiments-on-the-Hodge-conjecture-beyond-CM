import MumfordUpstream.ProjectiveRationalConnectedness
import MumfordUpstream.ProjectiveLineValuationStalks
import MumfordUpstream.ValuativeCurveMapExtension
import OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction

/-! A common nonempty open transports rational connectedness between
smooth projective complex varieties. The induced map of each rational
curve extends by properness on the actual projective line. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.ProjectiveLineValuationStalks MumfordUpstream.ValuativeCurveMapExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev P := compactPeriodParameterLine
private abbrev Variety := IntegralProjectiveVariety

private theorem rationalCurve_extend_open {Y : Variety} (U : P.left.Opens) (hU : Dense (U : Set P.left))
    (f : openSchemeOver P U ⟶ Y.toOver) :
    ∃ g : P ⟶ Y.toOver, openSchemeInclusion P U ≫ g = f := by
  let _ : IsIntegral P.left := complexProjectiveLine_isIntegral
  let _ : IsProper Y.toOver.hom := Y.presentation.isProper
  let _ : Y.toOver.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.toOver.hom]
    infer_instance
  obtain ⟨g,hg,hBase⟩ := exists_morphism_extending_open P.hom Y.toOver.hom
    valuationRing_stalk U hU f.left f.w
  exact ⟨Over.homMk g hBase, Over.OverMorphism.ext hg⟩

theorem rationallyConnected_of_commonNonemptyOpen {X Y : Variety} (hX : RationallyConnected X)
    (h : CommonNonemptyOpen X.toOver Y.toOver) : RationallyConnected Y := by
  obtain ⟨U,hU,i,j,hi,hj⟩ := h
  obtain ⟨V,hV,hCurve⟩ := hX
  let _ : IsOpenImmersion i.left := hi
  let _ : IsOpenImmersion j.left := hj
  let _ : IsIntegral X.toOver.left := X.property
  let A := i.left ⁻¹ᵁ V
  let W : Y.carrier.Opens := ⟨j.left '' (A : Set U.left),
    j.left.isOpenEmbedding.isOpenMap _ A.isOpen⟩
  have hW : W ≠ ⊥ := by
    have hV' : (V : Set X.carrier).Nonempty := by
      by_contra hn
      apply hV
      exact Opens.ext (Set.not_nonempty_iff_eq_empty.mp hn)
    have hI : IsPreirreducible (univ : Set X.carrier) := PreirreducibleSpace.isPreirreducible_univ
    obtain ⟨x,_,hx,hxV⟩ := hI (range i.left) V i.left.isOpenEmbedding.isOpen_range V.isOpen
      (by obtain ⟨u⟩ := hU; exact ⟨i.left u,mem_univ _,mem_range_self u⟩)
      (by obtain ⟨v,hv⟩ := hV'; exact ⟨v,mem_univ _,hv⟩)
    obtain ⟨u,rfl⟩ := hx
    have hu : j.left u ∈ W := ⟨u,hxV,rfl⟩
    intro hBot
    rw [hBot] at hu
    exact hu
  have hLift (y : schemeComplexPoints Y.toOver) (hy : schemeComplexPoints.underlying y ∈ W) :
      ∃ z : schemeComplexPoints U, schemeComplexPoints.map j z = y ∧
        schemeComplexPoints.underlying (schemeComplexPoints.map i z) ∈ V := by
    obtain ⟨z,hz,hzy⟩ : schemeComplexPoints.underlying y ∈ j.left '' (A : Set U.left) := hy
    obtain ⟨u,hu⟩ : y ∈ range (schemeComplexPoints.map j) := by
      rw [schemeComplexPoints.range_map_of_isOpenImmersion j]
      exact ⟨z,hzy⟩
    have he : schemeComplexPoints.underlying u = z := j.left.isOpenEmbedding.injective
      ((congrArg schemeComplexPoints.underlying hu).trans hzy.symm)
    refine ⟨u,hu,?_⟩
    change i.left (schemeComplexPoints.underlying u) ∈ V
    exact he.symm ▸ hz
  refine ⟨W,hW,fun x y hx hy => ?_⟩
  obtain ⟨a,ha,haV⟩ := hLift x hx
  obtain ⟨b,hb,hbV⟩ := hLift y hy
  obtain ⟨f,hfa,hfb⟩ := hCurve (schemeComplexPoints.map i a) (schemeComplexPoints.map i b) haV hbV
  let G := f.left ⁻¹ᵁ i.left.opensRange
  let m := IsOpenImmersion.lift i.left (G.ι ≫ f.left) (by
    rintro _ ⟨z,rfl⟩
    exact z.property)
  have hm : m ≫ i.left = G.ι ≫ f.left := IsOpenImmersion.lift_fac _ _ _
  let l : openSchemeOver P G ⟶ U := Over.homMk m (by
    change m ≫ U.hom = G.ι ≫ P.hom
    rw [← i.w, ← Category.assoc, hm, Category.assoc, f.w])
  have hl : l ≫ i = openSchemeInclusion P G ≫ f := Over.OverMorphism.ext hm
  have hMem (z : schemeComplexPoints P) (v : schemeComplexPoints U)
      (hz : z ≫ f = schemeComplexPoints.map i v) : schemeComplexPoints.underlying z ∈ G := by
    change schemeComplexPoints.underlying (z ≫ f) ∈ range i.left
    rw [hz]
    exact ⟨schemeComplexPoints.underlying v,rfl⟩
  let _ : IsIntegral P.left := complexProjectiveLine_isIntegral
  have hG : Dense (G : Set P.left) := G.isOpen.dense ⟨_,hMem _ a hfa⟩
  obtain ⟨g,hg⟩ := rationalCurve_extend_open G hG (l ≫ j)
  have hEnd (z : schemeComplexPoints P) (v : schemeComplexPoints U)
      (hz : z ≫ f = schemeComplexPoints.map i v) : z ≫ g = schemeComplexPoints.map j v := by
    let E := openSchemePointHomeomorph P G
    let z' := E.symm ⟨z,hMem z v hz⟩
    have hZ : z' ≫ openSchemeInclusion P G = z := by
      change schemeComplexPoints.map (openSchemeInclusion P G) z' = z
      rw [← openSchemePointHomeomorph_val]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨z,hMem z v hz⟩)
    have hv : z' ≫ l = v := by
      apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i).injective
      change z' ≫ l ≫ i = v ≫ i
      rw [hl, ← Category.assoc, hZ]
      exact hz
    rw [← hZ, Category.assoc, hg, ← Category.assoc, hv]
    rfl
  exact ⟨g,(hEnd _ _ hfa).trans ha,(hEnd _ _ hfb).trans hb⟩

#print axioms rationallyConnected_of_commonNonemptyOpen

end

end Mumford.Betti
