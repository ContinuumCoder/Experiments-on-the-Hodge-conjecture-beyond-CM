import MumfordUpstream.FourfoldBoundaryFromDegreeFive
import MumfordUpstream.DegreeFiveCurveGenerationFromLocalization
import MumfordUpstream.ClosedImmersionComplexPointRange
import MumfordUpstream.BettiRestrictionClosedSupport
import MumfordUpstream.ProjectiveFibreComponentResolution

/-! The actual complement of a nonempty algebraic open in a smooth
projective fourfold admits a finite cover by smooth projective threefolds. -/

namespace Mumford.Coniveau

open CategoryTheory AlgebraicGeometry Set Topology TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open Mumford.Betti
open Mumford.Mumford1969LeraySupportAssembly

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1700
set_option maxHeartbeats 4200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase

variable {X : Variety} {U : CS} (j : U ⟶ X.toOver)

private abbrev boundary := (range j.left)ᶜ

private def irreducibleBoundary [IsOpenImmersion j.left]
    (i : irreducibleComponents ↥(boundary j)) : IrreducibleCloseds X.carrier where
  carrier := Subtype.val '' i.val
  isIrreducible' := i.property.1.image _ continuous_subtype_val.continuousOn
  isClosed' := by
    have hW : IsClosed (boundary j) := j.left.isOpenEmbedding.isOpen_range.isClosed_compl
    exact hW.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents i.val i.property)

private theorem irreducibleBoundary_codim_positive [Nonempty U.left] [IsOpenImmersion j.left]
    (i : irreducibleComponents ↥(boundary j)) : 1 ≤ dimensionCodimension X (irreducibleBoundary j i) := by
  let _ : IsIntegral X.carrier := X.property
  let S := irreducibleBoundary j i
  let T := Cycles.Functoriality.Support.Construction.fullIrreducibleSupport X
  have hη : genericPoint X.carrier ∈ range j.left := by
    obtain ⟨u⟩ := (inferInstance : Nonempty U.left)
    apply ((genericPoint_spec X.carrier).mem_open_set_iff j.left.isOpenEmbedding.isOpen_range).mpr
    exact ⟨j.left u,⟨mem_univ _,mem_range_self u⟩⟩
  have hLT : S < T := by
    refine lt_of_le_of_ne (Set.subset_univ _) ?_
    intro h
    have hS : genericPoint X.carrier ∈ (S : Set X.carrier) := by
      rw [h]
      exact mem_univ _
    obtain ⟨y,_,hy⟩ := hS
    exact y.property (hy.symm ▸ hη)
  have hDim := Foundations.Scheme.SupportDimensionDrop.supportTranscendenceDimension_lt_of_lt
    S T X.structureMap hLT
  have hS := supportDimension_add_dimensionCodimension X S
  have hT := supportDimension_add_dimensionCodimension X T
  have hZero : dimensionCodimension X T = 0 :=
    Cycles.Functoriality.Support.Construction.fullIrreducibleSupport_codimension X
  change 1 ≤ dimensionCodimension X S
  omega

theorem exists_threefold_cover_open_complement (hX : X.complexDimension = 4)
    [Nonempty U.left] [IsOpenImmersion j.left] :
    ∃ (k : ℕ) (E : Fin k → Variety) (g : ∀ i, (E i).toOver ⟶ X.toOver),
      (∀ i, (E i).complexDimension = 3) ∧
      (⋃ i, range (pointsMap (g i))) = (range (schemeComplexPoints.map j))ᶜ := by
  classical
  let _ : IsProper X.toOver.hom := X.presentation.isProper
  let _ : IsNoetherian X.carrier := inferInstance
  let I := irreducibleComponents ↥(boundary j)
  let _ : Fintype I := (NoetherianSpace.finite_irreducibleComponents (α := ↥(boundary j))).fintype
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let p (i : I) := dimensionCodimension X (irreducibleBoundary j i)
  let Z (i : I) : DimensionCycleSupport X (p i) := ⟨irreducibleBoundary j i,rfl⟩
  let C := MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliaryVariety .E₀
  have hC : C.complexDimension = 1 :=
    MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliary_complexDimension _
  choose E g hE hG using fun i : Fin (Fintype.card I) =>
    exists_threefold_map_onto_support C hC (show X.complexDimension ≤ p (e i)+3 from by
      have hi := irreducibleBoundary_codim_positive j (e i)
      change 1 ≤ p (e i) at hi
      omega) (Z (e i))
  refine ⟨_,E,g,hE,?_⟩
  let into (i : I) : (Over.mk (Z i).structureMap : CS) ⟶ X.toOver :=
    Over.homMk (Z i).inclusion rfl
  have hRange (i : Fin (Fintype.card I)) : range (pointsMap (g i)) =
      schemeComplexPoints.underlying ⁻¹' (irreducibleBoundary j (e i) : Set X.carrier) := by
    rw [← hG]
    change range (schemeComplexPoints.map (into (e i))) = _
    have : IsClosedImmersion (into (e i)).left := inferInstanceAs (IsClosedImmersion (Z (e i)).inclusion)
    rw [MumfordUpstream.schemeComplexPoints_range_closedImmersion]
    congr 1
    exact range_reducedSupportι (irreducibleBoundary j (e i))
  rw [schemeComplexPoints.range_map_of_isOpenImmersion]
  ext y
  rw [mem_iUnion]
  simp only [hRange,mem_preimage,mem_compl_iff]
  constructor
  · rintro ⟨i,z,_,hz⟩
    exact hz ▸ z.property
  · intro hy
    let y₀ : ↥(boundary j) := ⟨schemeComplexPoints.underlying y,hy⟩
    let i : I := ⟨irreducibleComponent y₀, irreducibleComponent_mem_irreducibleComponents y₀⟩
    refine ⟨e.symm i,?_⟩
    rw [e.apply_symm_apply]
    exact ⟨y₀,mem_irreducibleComponent,rfl⟩

private theorem Betti_restrict_zero_of_mem_supportedCohomology_compl_range
    (X : Variety) {T : TopCat.{0}} (v : T ⟶ TopCat.of X.analyticSpace)
    (n : ℕ) {a : X.rationalCohomology n}
    (ha : a ∈ supportedCohomology X (range v)ᶜ n) :
    Functor.singularCohomologyPullback Q v n a = 0 := by
  let R : Set X.analyticSpace := range v
  let z := subspaceInclusion (TopCat.of X.analyticSpace) R
  have hv (x : T) : v x ∈ R := mem_range_self x
  let w : T ⟶ TopCat.of R :=
    TopCat.ofHom ⟨fun x => ⟨v x,hv x⟩, v.hom.continuous.subtype_mk hv⟩
  have hEq : w ≫ z = v := by ext x; rfl
  rw [supportedCohomology_eq_ker,compl_compl,LinearMap.mem_ker] at ha
  change Functor.singularCohomologyPullback Q z n a = 0 at ha
  rw [← hEq,Functor.singularCohomologyPullback_comp,ConcreteCategory.comp_apply,ha,map_zero]

theorem fourfold_openRestriction_kernel_eq_threefold_Gysin
    (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (hX : X.complexDimension = 4) [Nonempty U.left] [IsOpenImmersion j.left] :
    ∃ (k : ℕ) (E : Fin k → Variety) (g : ∀ i, (E i).toOver ⟶ X.toOver)
      (hE : ∀ i, (E i).complexDimension = 3),
      (schemeBettiMap Q 4 j).hom.ker =
        ⨆ i, (pushforward (g i) 2 4 4 (by rw [hE i]) (by rw [hX])).range := by
  obtain ⟨k,E,g,hE,hG⟩ := exists_threefold_cover_open_complement j hX
  refine ⟨k,E,g,hE,le_antisymm ?_ ?_⟩
  · intro a ha
    have hs := mem_supportedCohomology_compl_range_of_Betti_restrict_zero X
      (schemeComplexPointsFunctor.map j) (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j)
      4 a ha
    change a ∈ supportedCohomology X (range (schemeComplexPoints.map j))ᶜ 4 at hs
    rw [← hG] at hs
    exact degreeFour_boundary_from_degreeFive localization X hX k E g hE hs
  · apply iSup_le
    intro i a ha
    obtain ⟨c,rfl⟩ := ha
    let J := schemeComplexPointsFunctor.map j
    let Z : Set X.analyticSpace := (range J)ᶜ
    have hZ : IsClosed Z := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isOpen_range.isClosed_compl
    have hs (x) : pointsMap (g i) x ∈ Z := by
      change pointsMap (g i) x ∈ (range (schemeComplexPoints.map j))ᶜ
      rw [← hG]
      exact mem_iUnion.mpr ⟨i,mem_range_self x⟩
    have hz := pushforward_mem_supportedCohomology_in_degree (g i) 2 4 4
      (by rw [hE i]) (by rw [hX]) hZ hs c
    exact Betti_restrict_zero_of_mem_supportedCohomology_compl_range X
      (T := schemeComplexPointsFunctor.obj U) J 4 hz

#print axioms exists_threefold_cover_open_complement
#print axioms fourfold_openRestriction_kernel_eq_threefold_Gysin

end
end Mumford.Coniveau
