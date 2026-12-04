import MumfordUpstream.GaussianOrderedAffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The proper scheme-theoretic graph of the original Gaussian parameter. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Mumford.Cubic MumfordUpstream.CyclicPeriodCompactCurve
open OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

private theorem product_structure_isProper (X Y : CS) [IsProper X.hom] [IsProper Y.hom] :
    IsProper (X ⨯ Y).hom := by
  rw [← (prod.fst (X := X) (Y := Y)).w, ← Over.prodLeftIsoPullback_hom_fst,
    Category.assoc]
  infer_instance

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The actual ordered product of the five compact curves is proper. -/
theorem gaussianCompactProduct_isProper : IsProper (gaussianCompactProductScheme p hp).hom := by
  let C := compactPeriodOver .gaussian p hp
  let E := compactOver .E₀
  let F := compactOver .E_g
  let : IsProper C.hom := compactPeriodStructureMap_isProper .gaussian p hp
  let : IsProper E.hom := compactStructureMap_isProper .E₀
  let : IsProper F.hom := compactStructureMap_isProper .E_g
  let : IsProper (E ⨯ F).hom := product_structure_isProper E F
  let : IsProper (C ⨯ (E ⨯ F)).hom := product_structure_isProper C _
  let : IsProper (C ⨯ (C ⨯ (E ⨯ F))).hom := product_structure_isProper C _
  exact product_structure_isProper C _

private abbrev A := gaussianCompactProductScheme p hp
private abbrev U := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev P := compactPeriodParameterLine
private abbrev j := gaussianOrderedAffineChartOpen p hp
private abbrev c := gaussianOrderedAffineParameter p

private abbrev M := pullback (A p hp).hom P.hom
private abbrev N := pullback (U p).hom P.hom

private def graphInAffine : (U p).left ⟶ N p :=
  pullback.lift (𝟙 _) (c p).left (by rw [Category.id_comp, (c p).w])

private theorem graphInAffine_isClosedImmersion : IsClosedImmersion (graphInAffine p) := by
  let : IsSeparated P.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  let e := pullback.congrHom (c p).w (rfl : P.hom = P.hom)
  let g := pullback.lift (𝟙 (U p).left) (c p).left (Category.id_comp ((c p).left ≫ P.hom))
  have h : graphInAffine p = g ≫ e.hom := by
    apply pullback.hom_ext
    · simp [graphInAffine, g, e]
    · simp [graphInAffine, g, e]
  rw [h]
  let : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion
    (pullback.lift (𝟙 (U p).left) (c p).left (Category.id_comp ((c p).left ≫ P.hom))))
  infer_instance

private def affineProductMap : N p ⟶ M p hp :=
  pullback.map (U p).hom P.hom (A p hp).hom P.hom (j p hp).left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (j p hp).w.symm) (by simp)

private theorem affineProductMap_isOpenImmersion : IsOpenImmersion (affineProductMap p hp) := by
  unfold affineProductMap
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (gaussianOrderedAffineChartOpen_isOpenImmersion p hp) (inferInstance : IsOpenImmersion (𝟙 P.left))
    (j p hp).w.symm (Category.id_comp P.hom).symm

/-- The graph of the original parameter from the ordered marked affine
open to the product of the compact ordered variety and parameter line. -/
def graphInProduct : (U p).left ⟶ M p hp := graphInAffine p ≫ affineProductMap p hp

private instance graphInProduct_isImmersion : IsImmersion (graphInProduct p hp) := by
  let : IsClosedImmersion (graphInAffine p) := graphInAffine_isClosedImmersion p
  let : IsOpenImmersion (affineProductMap p hp) := affineProductMap_isOpenImmersion p hp
  unfold graphInProduct
  infer_instance

private theorem ambient_structure_isProper :
    IsProper ((pullback.fst (A p hp).hom P.hom) ≫ (A p hp).hom) := by
  let : IsProper P.hom := ProjectiveLine.structureMap_isProper ℂ
  let : IsProper (A p hp).hom := gaussianCompactProduct_isProper p hp
  infer_instance

private instance graphInProduct_quasiCompact : QuasiCompact (graphInProduct p hp) := by
  have h := ambient_structure_isProper p hp
  have : (M p hp).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (pullback.fst (A p hp).hom P.hom ≫ (A p hp).hom)]
    infer_instance
  have : CompactSpace (U p).left := inferInstanceAs (CompactSpace (Spec (.of (OrderedAffineRing p))))
  infer_instance

/-- The scheme-theoretic image of the original graph is a closed proper
compactification, with the original affine graph as an open subscheme. -/
def gaussianCompactGraph : CS :=
  Over.mk ((graphInProduct p hp).imageι ≫ pullback.fst (A p hp).hom P.hom ≫ (A p hp).hom)

def gaussianCompactGraphToProduct : gaussianCompactGraph p hp ⟶ A p hp :=
  Over.homMk ((graphInProduct p hp).imageι ≫ pullback.fst (A p hp).hom P.hom) (Category.assoc _ _ _)

def gaussianCompactGraphParameter : gaussianCompactGraph p hp ⟶ P :=
  Over.homMk ((graphInProduct p hp).imageι ≫ pullback.snd (A p hp).hom P.hom) (by
    change ((graphInProduct p hp).imageι ≫ pullback.snd (A p hp).hom P.hom) ≫ P.hom =
      (graphInProduct p hp).imageι ≫ pullback.fst (A p hp).hom P.hom ≫ (A p hp).hom
    rw [Category.assoc, ← pullback.condition])

theorem gaussianCompactGraphToProduct_isProper : IsProper (gaussianCompactGraphToProduct p hp).left := by
  let : IsProper P.hom := ProjectiveLine.structureMap_isProper ℂ
  change IsProper ((graphInProduct p hp).imageι ≫ pullback.fst (A p hp).hom P.hom)
  infer_instance

theorem gaussianCompactGraph_isProper : IsProper (gaussianCompactGraph p hp).hom := by
  let : IsProper (gaussianCompactGraphToProduct p hp).left := gaussianCompactGraphToProduct_isProper p hp
  let : IsProper (A p hp).hom := gaussianCompactProduct_isProper p hp
  rw [← (gaussianCompactGraphToProduct p hp).w]
  infer_instance

theorem gaussianCompactGraphParameter_isProper : IsProper (gaussianCompactGraphParameter p hp).left := by
  let f := (gaussianCompactGraphParameter p hp).left
  let : IsSeparated P.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  have : IsProper (f ≫ P.hom) := (gaussianCompactGraphParameter p hp).w.symm ▸ gaussianCompactGraph_isProper p hp
  exact IsProper.of_comp f P.hom

@[reassoc] private theorem graphInProduct_fst : graphInProduct p hp ≫ pullback.fst (A p hp).hom P.hom = (j p hp).left := by
  simp [graphInProduct, affineProductMap, graphInAffine, pullback.map]

private theorem graphInProduct_snd : graphInProduct p hp ≫ pullback.snd (A p hp).hom P.hom = (c p).left := by
  simp [graphInProduct, affineProductMap, graphInAffine, pullback.map]

/-- The original graph maps by a dense open immersion into its
scheme-theoretic closure. -/
def gaussianAffineGraphOpen : U p ⟶ gaussianCompactGraph p hp :=
  Over.homMk (graphInProduct p hp).toImage (by
    change (graphInProduct p hp).toImage ≫
      (graphInProduct p hp).imageι ≫ pullback.fst (A p hp).hom P.hom ≫ (A p hp).hom = _
    rw [← Category.assoc, ← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc,
      graphInProduct_fst_assoc, (j p hp).w])

theorem gaussianAffineGraphOpen_isOpenImmersion : IsOpenImmersion (gaussianAffineGraphOpen p hp).left := by
  change IsOpenImmersion (graphInProduct p hp).toImage
  infer_instance

theorem gaussianAffineGraphOpen_isDominant : IsDominant (gaussianAffineGraphOpen p hp).left := by
  change IsDominant (graphInProduct p hp).toImage
  infer_instance

theorem gaussianAffineGraphOpen_toProduct :
    gaussianAffineGraphOpen p hp ≫ gaussianCompactGraphToProduct p hp = j p hp := by
  apply Over.OverMorphism.ext
  change (graphInProduct p hp).toImage ≫ (graphInProduct p hp).imageι ≫
    pullback.fst (A p hp).hom P.hom = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, graphInProduct_fst]

theorem gaussianAffineGraphOpen_parameter :
    gaussianAffineGraphOpen p hp ≫ gaussianCompactGraphParameter p hp = c p := by
  apply Over.OverMorphism.ext
  change (graphInProduct p hp).toImage ≫ (graphInProduct p hp).imageι ≫
    pullback.snd (A p hp).hom P.hom = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, graphInProduct_snd]

private theorem affineProductMap_range :
    range (affineProductMap p hp) =
      pullback.fst (A p hp).hom P.hom ⁻¹' range (j p hp).left := by
  unfold affineProductMap
  rw [Scheme.Pullback.range_map]
  simp

/-- The affine graph is the full inverse image of the specified product
open in the actual compact graph. This includes all scheme points. -/
theorem gaussianAffineGraphOpen_range :
    range (gaussianAffineGraphOpen p hp).left =
      (gaussianCompactGraphToProduct p hp).left ⁻¹' range (j p hp).left := by
  let g := graphInAffine p
  let m := affineProductMap p hp
  let f := graphInProduct p hp
  let i := f.imageι
  let u := gaussianAffineGraphOpen p hp
  let a := gaussianCompactGraphToProduct p hp
  have hui : u.left ≫ i = f := f.toImage_imageι
  have ha : u.left ≫ a.left = (j p hp).left :=
    congrArg (fun h : U p ⟶ A p hp => h.left) (gaussianAffineGraphOpen_toProduct p hp)
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (congrArg (fun k : (U p).left ⟶ (A p hp).left => k z) ha).symm⟩
  · intro hx
    have hm : i x ∈ range m := by
      change i x ∈ range (affineProductMap p hp)
      rw [affineProductMap_range]
      exact hx
    obtain ⟨y, hy⟩ := hm
    have hix : i x ∈ closure (range f) := by
      rw [← Scheme.Hom.support_ker f, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    have hm' : IsOpenImmersion m := affineProductMap_isOpenImmersion p hp
    have hS : range f = m '' range g := by
      rw [← Set.range_comp]
      rfl
    have hy' : y ∈ closure (range g) := by
      rw [m.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image, Set.mem_preimage, ← hS, hy]
      exact hix
    let : IsClosedImmersion g := graphInAffine_isClosedImmersion p
    have hg : IsClosed (range g) := (IsClosedImmersion.isClosedEmbedding g).isClosed_range
    obtain ⟨z, hz⟩ := hg.closure_eq ▸ hy'
    refine ⟨z, i.isEmbedding.injective ?_⟩
    have hz' := congrArg (fun k : (U p).left ⟶ M p hp => k z) hui
    exact hz'.trans ((congrArg (fun t => m t) hz).trans hy)

/-- This open is identified with the scheme pullback over the marked
affine product. -/
theorem gaussianAffineGraphOpen_isPullback :
    IsPullback (𝟙 (U p).left) (gaussianAffineGraphOpen p hp).left
      (j p hp).left (gaussianCompactGraphToProduct p hp).left := by
  let : IsOpenImmersion (gaussianAffineGraphOpen p hp).left := gaussianAffineGraphOpen_isOpenImmersion p hp
  apply IsOpenImmersion.isPullback
  · rw [Category.id_comp, ← Over.comp_left, gaussianAffineGraphOpen_toProduct]
  · apply TopologicalSpace.Opens.ext
    exact (gaussianAffineGraphOpen_range p hp).symm

/-- Both boundary fibres on ordinary complex points map into the
complement of the marked product open. -/
theorem gaussianCompactGraph_boundary (x : schemeComplexPoints (gaussianCompactGraph p hp))
    (hx : schemeComplexPoints.map (gaussianCompactGraphParameter p hp) x = finiteParameterPoint 0 ∨
      schemeComplexPoints.map (gaussianCompactGraphParameter p hp) x = reciprocalParameterPoint 0) :
    gaussianCompactProductPoint p hp (schemeComplexPoints.map (gaussianCompactGraphToProduct p hp) x) ∉
      range (compactOrderedInclusion p hp) := by
  intro h
  obtain ⟨z, hz⟩ := (gaussianOrderedAffineChartOpen_pointRange_iff p hp _).mpr h
  have hz' : (j p hp).left (schemeComplexPoints.underlying z) =
      (gaussianCompactGraphToProduct p hp).left (schemeComplexPoints.underlying x) :=
    congrArg schemeComplexPoints.underlying hz
  let : IsOpenImmersion (gaussianAffineGraphOpen p hp).left := gaussianAffineGraphOpen_isOpenImmersion p hp
  have hx' : x ∈ range (schemeComplexPoints.map (gaussianAffineGraphOpen p hp)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    change schemeComplexPoints.underlying x ∈ range (gaussianAffineGraphOpen p hp).left
    rw [gaussianAffineGraphOpen_range]
    exact ⟨schemeComplexPoints.underlying z, hz'⟩
  obtain ⟨w, rfl⟩ := hx'
  rw [← schemeComplexPoints.map_comp, gaussianAffineGraphOpen_parameter] at hx
  obtain ⟨χ, rfl⟩ := (affineSchemePointEquiv (OrderedAffineRing p)).surjective w
  obtain ⟨hc, hNZ⟩ := unitParameterMorphism_point (gaussianOrderedAffineParameterUnit p) χ
  change schemeComplexPoints.map (unitParameterMorphism (gaussianOrderedAffineParameterUnit p))
    (affineSchemePointEquiv _ χ) = finiteParameterPoint 0 ∨
    schemeComplexPoints.map (unitParameterMorphism (gaussianOrderedAffineParameterUnit p))
      (affineSchemePointEquiv _ χ) = reciprocalParameterPoint 0 at hx
  rw [hc] at hx
  rcases hx with hx | hx
  · exact hNZ (nativeFiniteParameterPoint_injective hx)
  · exact nativeFiniteParameterPoint_ne_infinity _ hx

#print axioms gaussianCompactGraph_isProper
#print axioms gaussianAffineGraphOpen_isOpenImmersion
#print axioms gaussianAffineGraphOpen_isDominant
#print axioms gaussianAffineGraphOpen_toProduct
#print axioms gaussianAffineGraphOpen_parameter
#print axioms gaussianAffineGraphOpen_range
#print axioms gaussianAffineGraphOpen_isPullback
#print axioms gaussianCompactGraph_boundary

end

end MumfordUpstream.GaussianAuxiliaryCurves
