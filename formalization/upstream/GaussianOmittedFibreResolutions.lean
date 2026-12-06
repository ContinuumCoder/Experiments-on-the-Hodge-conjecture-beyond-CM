import MumfordUpstream.GaussianDeletedFibreCover
import MumfordUpstream.CurveFibreComponentCodimension
import MumfordUpstream.ProjectiveFibreComponentResolution
import MumfordUpstream.ClosedImmersionComplexPointRange

/-! Projective resolutions of the actual components of the omitted
Gaussian fibres, using their reduced closed scheme structures. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open Mumford.Betti MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.PrincipalCurveFibre MumfordUpstream.ProjectiveFibreComponentResolution
open ProjectiveResolutionDimension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev B := compactPeriodParameterLine

private def componentMap {F : CS} (C : irreducibleComponents F.left) : componentOver F C ⟶ F :=
  Over.homMk (componentInclusion C) rfl

private theorem exists_resolvedFibreComponent (X : Variety) (hX : X.complexDimension = 5)
    (f : X.toOver ⟶ B) (hDom : IsDominant f.left) (s : schemeComplexPoints B)
    [IsClosedImmersion (complexFibreProjection f s).left]
    (C : irreducibleComponents (actualComplexFibre f s).left) :
    ∃ (D : Variety) (r : D.toOver ⟶ componentOver (actualComplexFibre f s) C),
      D.complexDimension = 4 ∧ IsProper r.left ∧
        ∃ e : D.carrier.PartialIso (componentScheme C),
          e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι := by
  let F := actualComplexFibre f s
  let i := (componentMap (F := F) C) ≫ complexFibreProjection f s
  let _ : IsClosedImmersion (componentMap (F := F) C).left :=
    inferInstanceAs (IsClosedImmersion (componentInclusion C))
  let _ : IsClosedImmersion i.left := inferInstanceAs
    (IsClosedImmersion ((componentMap (F := F) C).left ≫ (complexFibreProjection f s).left))
  let P := X.presentation.projective
  let _ : IsClosedImmersion P.embedding := P.closedImmersion
  let Q : ProjectivePresentation (componentScheme C) (componentOver F C).hom :=
    ⟨P.ambientDimension, i.left ≫ P.embedding, inferInstance, by
      rw [Category.assoc, P.over_base]
      exact i.w⟩
  obtain ⟨D, φ, hφ, hP, ⟨e,he⟩, _⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities
      (componentScheme C) (componentOver F C).hom Q
  let r : D.toOver ⟶ componentOver F C := Over.homMk φ hφ
  let _ : IsIntegral (componentOver F C).left := inferInstanceAs (IsIntegral (componentScheme C))
  let _ : IsIntegral X.toOver.left := X.property
  let _ : LocallyOfFiniteType X.structureMap := inferInstance
  let _ : IsLocallyNoetherian X.toOver.left := LocallyOfFiniteType.isLocallyNoetherian X.structureMap
  let _ : IsDominant f.left := hDom
  have hCo : Order.coheight (i.left (genericPoint (componentScheme C))) = 1 := by
    change Order.coheight (pullback.fst f.left s.left (componentInclusion C (genericPoint (componentScheme C)))) = 1
    rw [componentInclusion_genericPoint]
    exact coheight_fibreComponent_of_dominant_projectiveLine f.left s C
  have hDimension := DivisorClass.Chern.SupportCodimension.Construction.pointClosure_dimension_add_one
    X.structureMap (i.left (genericPoint (componentScheme C))) hCo
  have hSupp := IntersectionTheory.ProjectionFormula.Closed.PointClosureDimension.dimension
    i.left X.structureMap (genericPoint (componentScheme C))
  have hTop : CycleClass.Geometric.StratumClosure.integralImageClosure (𝟙 (componentScheme C)) =
      irreducibleSetEquivPoints.symm (genericPoint (componentScheme C)) := by
    apply irreducibleSetEquivPoints.injective
    rw [Divisors.LineBundles.Integral.ClosedImage.BundleCycles.integralClosedImage_genericPoint,
      irreducibleSetEquivPoints.apply_symm_apply]
    rfl
  have hTrdeg := CycleClass.Geometric.StratumClosure.schemeTranscendenceDimension_eq_imageClosure
    (𝟙 (componentScheme C)) (componentOver F C).hom
  rw [Category.id_comp, hTop] at hTrdeg
  change SupportDimension.supportTranscendenceDimension
    (irreducibleSetEquivPoints.symm (genericPoint (componentScheme C))) (i.left ≫ X.toOver.hom) = _ at hSupp
  rw [i.w, ← hTrdeg, ← schemeDimension_eq_of_birational r e he] at hSupp
  have hSum : D.complexDimension + 1 = X.complexDimension :=
    (congrArg (fun d : ℕ => d + 1) hSupp).trans
      (hDimension.trans X.complexDimension_eq_transcendenceDimension.symm)
  rw [hX] at hSum
  exact ⟨D, r, by omega, hP, e, he⟩

/-- The actual omitted fibres have smooth projective component covers,
with the required dimension and birational comparison on any integral
open meeting a component. -/
theorem classicalProjectiveCurveFibreResolutions : ClassicalProjectiveCurveFibreResolutions := by
  classical
  intro X hX f hf s
  let F := actualComplexFibre f s
  let i := complexFibreProjection f s
  let _ : IsSeparated B.hom := inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let _ : IsClosedImmersion s.left := schemeComplexPoint_isClosedImmersion s
  let _ : IsClosedImmersion i.left :=
    inferInstanceAs (IsClosedImmersion (pullback.fst f.left s.left))
  let _ : IsNoetherian X.carrier := X.presentation.projective.isNoetherian
  let _ : NoetherianSpace X.carrier := inferInstance
  let _ : NoetherianSpace X.toOver.left := inferInstanceAs (NoetherianSpace X.carrier)
  let _ : NoetherianSpace F.left := i.left.isClosedEmbedding.isEmbedding.noetherianSpace
  let I := irreducibleComponents F.left
  let _ : Fintype I := (NoetherianSpace.finite_irreducibleComponents (α := F.left)).fintype
  let τ : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  choose D r hd hr e he using (fun C : I => exists_resolvedFibreComponent X hX f hf s C)
  let j (a : I) : (D a).toOver ⟶ F := r a ≫ componentMap a
  refine ⟨⟨Fintype.card I, fun a => D (τ a), fun a => j (τ a), ?_, fun a => hd (τ a), ?_⟩⟩
  · ext y
    simp only [mem_univ, iff_true]
    obtain ⟨S, hS, hy⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      {schemeComplexPoints.underlying y} isIrreducible_singleton
    let a : I := ⟨S,hS⟩
    have hRange : y ∈ range (schemeComplexPoints.map (componentMap (F := F) a)) := by
      let _ : IsClosedImmersion (componentMap (F := F) a).left :=
        inferInstanceAs (IsClosedImmersion (componentInclusion a))
      rw [MumfordUpstream.schemeComplexPoints_range_closedImmersion]
      change schemeComplexPoints.underlying y ∈ range (componentInclusion a)
      rw [range_reducedSupportι]
      exact hy (mem_singleton _)
    obtain ⟨z,hz⟩ := hRange
    obtain ⟨u,hu⟩ := resolution_map_complexPoints_surjective a (r a) (hr a) (e a) (he a) z
    refine mem_iUnion.mpr ⟨τ.symm a, ?_⟩
    rw [τ.apply_symm_apply]
    refine ⟨u, ?_⟩
    exact ((congrArg (schemeComplexPoints.map (componentMap (F := F) a)) hu).trans hz : _)
  · intro a T v hT hv hMeet
    let C := τ a
    obtain ⟨z, ⟨x,hx⟩, ⟨y,hy⟩⟩ := hMeet
    have hLeft : schemeComplexPoints.underlying z ∈ range v.left :=
      ⟨schemeComplexPoints.underlying x, congrArg schemeComplexPoints.underlying hx⟩
    have hRight : schemeComplexPoints.underlying z ∈ C.val := by
      rw [← hy]
      change (componentInclusion C) ((r C).left (schemeComplexPoints.underlying y)) ∈ C.val
      have hm := mem_range_self (f := componentInclusion C)
        ((r C).left (schemeComplexPoints.underlying y))
      rwa [range_reducedSupportι] at hm
    exact commonNonemptyOpen_of_resolved_component C (r C) (e C) (he C) v hT hv
      ⟨schemeComplexPoints.underlying z, hLeft, hRight⟩

#print axioms classicalProjectiveCurveFibreResolutions

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
