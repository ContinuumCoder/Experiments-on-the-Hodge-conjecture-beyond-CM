import MumfordUpstream.DegreeFiveConiveauCurveGeneration
import MumfordUpstream.ProjectiveBoundaryLocalization
import MumfordUpstream.ProjectiveResolutionDimension
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong

/-! The same bottom-weight localization used for boundary divisors
also gives the supported Gysin image in codimension two. A product
with a smooth projective curve raises the dimension of a source
without changing its image. -/

namespace Mumford.Mumford1969LeraySupportAssembly

open AlgebraicGeometry CategoryTheory Set
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open Mumford.Betti
open Mumford.GeometricCorrespondences
  (nativeProduct nativeProductFst nativeProductPointIso nativeProductPointIso_fst nativeProduct_dim)
open Mumford.Coniveau (Support supportedCohomology supportedCohomology_le_divisorGysin_of_cover
  ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.ProjectiveResolutionDimension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem productProjection_surjective (W C : Variety) :
    Function.Surjective (pointsMap (nativeProductFst W C)) := by
  obtain ⟨c⟩ := C.complexPoints_nonempty
  intro w
  let e := nativeProductPointIso W C
  let z : TopCat.of (W.analyticSpace × C.analyticSpace) := (w,c)
  refine ⟨e.hom z, ?_⟩
  change (e.hom ≫ pointsMap (nativeProductFst W C)) z = w
  have h : e.hom ≫ pointsMap (nativeProductFst W C) =
      TopCat.prodFst (X := TopCat.of W.analyticSpace) (Y := TopCat.of C.analyticSpace) :=
    nativeProductPointIso_fst W C
  rw [h]
  rfl

private theorem exists_padded_model (C : Variety) (hC : C.complexDimension = 1) (D : Variety)
    (k : ℕ) : ∃ (W : Variety) (π : W.toOver ⟶ D.toOver),
      W.complexDimension = D.complexDimension + k ∧ Function.Surjective (pointsMap π) := by
  induction k with
  | zero =>
    refine ⟨D,𝟙 _,(Nat.add_zero _).symm,?_⟩
    change Function.Surjective (schemeComplexPoints.map (𝟙 D.toOver))
    intro d
    exact ⟨d,schemeComplexPoints.map_id d⟩
  | succ k ih =>
    obtain ⟨W,π,hW,hπ⟩ := ih
    let q := nativeProductFst W C
    refine ⟨nativeProduct W C,q ≫ π,?_,?_⟩
    · rw [nativeProduct_dim, hW, hC]
      omega
    · intro d
      obtain ⟨w,hw⟩ := hπ d
      obtain ⟨z,hz⟩ := productProjection_surjective W C w
      refine ⟨z,?_⟩
      change schemeComplexPoints.map (q ≫ π) z = d
      rw [schemeComplexPoints.map_comp, show schemeComplexPoints.map q z = w from hz]
      exact hw

/-- Resolve an integral projective support of dimension at most three and
pad the source by a product with a projective curve when necessary. -/
theorem exists_threefold_map_onto_support (C : Variety) (hC : C.complexDimension = 1)
    {P : Variety} {p : ℕ} (hp : P.complexDimension ≤ p+3)
    (Z : DimensionCycleSupport P p) :
    ∃ (W : Variety) (f : W.toOver ⟶ P.toOver), W.complexDimension = 3 ∧
      range Z.analyticInclusion = range (pointsMap f) := by
  obtain ⟨D,π,hπ,hProp,⟨b,hb⟩,_⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Z.scheme Z.structureMap
      Z.projectivePresentation
  let R := Over.mk Z.structureMap
  let r : D.toOver ⟶ R := Over.homMk π hπ
  let j : R ⟶ P.toOver := Over.homMk Z.inclusion rfl
  let _ : IsIntegral R.left := inferInstanceAs (IsIntegral Z.scheme)
  let _ : IsProper r.left := hProp
  have hD := schemeDimension_eq_of_birational r b hb
  have hDim := Z.dimension_add_codimension
  rw [← P.complexDimension_eq_transcendenceDimension] at hDim
  change D.complexDimension = SupportDimension.supportTranscendenceDimension Z.1 P.structureMap at hD
  have hLe : D.complexDimension ≤ 3 := by omega
  obtain ⟨W, q, hW, hq⟩ := exists_padded_model C hC D (3 - D.complexDimension)
  let f := q ≫ r ≫ j
  refine ⟨W,f,by omega,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    have hπSurj := schemeComplexPoints_map_surjective_of_properPartialIso r b hb
    obtain ⟨d, hd⟩ := hπSurj z
    obtain ⟨w, hw⟩ := hq d
    refine ⟨w,?_⟩
    change schemeComplexPoints.map (q ≫ r ≫ j) w = schemeComplexPoints.map j z
    rw [schemeComplexPoints.map_comp, schemeComplexPoints.map_comp,
      show schemeComplexPoints.map q w = d from hw, hd]
  · rintro _ ⟨w,rfl⟩
    refine ⟨schemeComplexPoints.map r (schemeComplexPoints.map q w), ?_⟩
    change schemeComplexPoints.map j (schemeComplexPoints.map r (schemeComplexPoints.map q w)) =
      schemeComplexPoints.map (q ≫ r ≫ j) w
    rw [schemeComplexPoints.map_comp,schemeComplexPoints.map_comp]

private theorem exists_threefold_cover_of_support (C : Variety) (hC : C.complexDimension = 1)
    {P : Variety} (hP : P.complexDimension = 5) {p : ℕ} (hp : 2 ≤ p)
    (Z : DimensionCycleSupport P p) :
    ∃ (W : Variety) (f : W.toOver ⟶ P.toOver), W.complexDimension = 3 ∧
      range Z.analyticInclusion ⊆ range (pointsMap f) := by
  obtain ⟨W,f,hW,hRange⟩ := exists_threefold_map_onto_support C hC (by omega) Z
  exact ⟨W,f,hW,hRange.le⟩

/-- A finite algebraic support of codimension at least two in a
fivefold gives, via bottom-weight localization, a finite sum of
Gysin maps from smooth projective threefolds. -/
theorem degreeFiveCurveGeneration_of_boundaryLocalization
    (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (C : Variety) (hC : C.complexDimension = 1) (P : Variety) (hP : P.complexDimension = 5) :
    DegreeFiveCurveGeneration P := by
  classical
  apply degreeFiveCurveGeneration_of_resolved_supported_image P hP
  intro A
  let _ := Fintype.ofFinite A.index
  let r := Fintype.card A.index
  let e : Fin r ≃ A.index := (Fintype.equivFin A.index).symm
  choose W f hW hRange using fun i : Fin r =>
    exists_threefold_cover_of_support C hC hP (A.codimension_ge (e i)) (A.component (e i))
  let D (i : Fin r) := nativeProduct (W i) C
  let q (i : Fin r) := nativeProductFst (W i) C
  let j (i : Fin r) := q i ≫ f i
  have hD (i : Fin r) : 3 + 5 = 2 * (D i).complexDimension := by
    rw [show (D i).complexDimension = 4 from (nativeProduct_dim _ _).trans (by simp [hW,hC])]
  have hX : 5 + 5 = 2 * P.complexDimension := by simp [hP]
  have hCover : A.points ⊆ ⋃ i, range (pointsMap (j i)) := by
    intro x hx
    obtain ⟨ι,hι⟩ := mem_iUnion.mp hx
    let i := e.symm ι
    have hι' : x ∈ range (A.component (e i)).analyticInclusion := by
      change x ∈ range (A.component (e (e.symm ι))).analyticInclusion
      rw [e.apply_symm_apply]
      exact hι
    obtain ⟨w,hw⟩ := hRange i hι'
    obtain ⟨z,hz⟩ := productProjection_surjective (W i) C w
    apply mem_iUnion.mpr
    refine ⟨i, z, ?_⟩
    change schemeComplexPoints.map (q i ≫ f i) z = x
    rw [schemeComplexPoints.map_comp, show schemeComplexPoints.map (q i) z = w from hz]
    exact hw
  have hImage := supportedCohomology_le_divisorGysin_of_cover localization P hX r D j
    (fun i => projectiveMap_isProper (j i)) hD A.points hCover
  refine ⟨r,W,hW,f,?_⟩
  intro x hx
  have hx' : x ∈ ⨆ i ∈ (Finset.univ : Finset (Fin r)), (pushforward (j i) 3 5 5 (hD i) hX).range := by
    simpa using hImage hx
  obtain ⟨v,hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp hx'
  choose u hu using fun i => (v i).property
  let hW' (i : Fin r) : 1 + 5 = 2 * (W i).complexDimension := by simp [hW]
  refine ⟨fun i => pushforward (q i) 3 1 5 (hD i) (hW' i) (u i), ?_⟩
  calc
    x = ∑ i, (v i : P.rationalCohomology 5) := hv.symm
    _ = ∑ i, pushforward (j i) 3 5 5 (hD i) hX (u i) := Finset.sum_congr rfl fun i _ => (hu i).symm
    _ = _ := Finset.sum_congr rfl fun i _ =>
      (pushforward_comp_eval (q i) (f i) 3 1 5 5 (hD i) (hW' i) hX (u i)).symm

#print axioms degreeFiveCurveGeneration_of_boundaryLocalization

end

end Mumford.Mumford1969LeraySupportAssembly
