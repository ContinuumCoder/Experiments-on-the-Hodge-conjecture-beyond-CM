import MumfordUpstream.CubicLocalPolePresheaf
import MumfordUpstream.CubicLocalPoleCochainGerm

/-! The ordinary Betti realization on the actual local quotient by
simple-pole derivatives in the finite chart containing both witness points. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

private abbrev X := TopCat.of AmbientModel
private abbrev C := ModuleCat.{0} ℂ
private abbrev S := finiteESingularSet
private abbrev A := affineComplement finiteEChart
private abbrev P := relativeCohomologyPresheaf (ModuleCat.of ℂ ℂ) X (A : Set X) 6
private abbrev N (p : ℕ) : X.Presheaf C := modelHolomorphicFormsPresheaf p
private abbrev N₅ : X.Presheaf C := vanishingFormsPresheaf 5 S

private def dNumerator (V : Opens X) :
    Holomorphic.DeRhamComplex.forms AmbientModel V 4 →ₗ[ℂ]
      Holomorphic.DeRhamComplex.forms AmbientModel V 5 :=
  let f : C^∞⟮𝓘(ℂ, AmbientModel), V; 𝓘(ℂ), ℂ⟯ :=
    ⟨fun x => ambientDefiningFunction finiteEChart x.val,
      (ambientDefiningFunction_contDiff finiteEChart ∞).contMDiff.comp contMDiff_subtype_val⟩
  let d := Holomorphic.DeRhamComplex.differential AmbientModel V 4
  (2 : ℂ) • ((Holomorphic.FunctionMultiplication.multiplyByHolomorphicFunction f 5).comp d) -
    d.comp (Holomorphic.FunctionMultiplication.multiplyByHolomorphicFunction f 4)

private theorem dNumerator_condition (V : Opens X)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel V 4) :
    dNumerator V η ∈ vanishingFormsOnOpen 5 S V := by
  intro x hx
  obtain ⟨v,hv,he⟩ := hx
  have h := ambientDefiningFunction_at_singular_witness v hv
  have h0 : ambientDefiningFunction finiteEChart x.val = 0 := he ▸ h.1
  have h1 : fderiv ℝ (ambientDefiningFunction finiteEChart) x.val = 0 := he ▸ h.2
  exact affinePoleDifferentialNumeratorOnOpen_at_singular finiteEChart 4 V η x h0 h1

private theorem dNumerator_natural {V W : Opens X} (h : V ≤ W)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel W 4) :
    dNumerator V (holomorphicOpenRestriction h 4 η) =
      holomorphicOpenRestriction h 5 (dNumerator W η) := by
  apply affinePoleOnOpen_injective finiteEChart 5 2 V
  change affinePoleOnOpen finiteEChart 5 2 V
    (affinePoleDifferentialNumeratorOnOpen finiteEChart 4 V (holomorphicOpenRestriction h 4 η)) =
    affinePoleOnOpen finiteEChart 5 2 V
      (holomorphicOpenRestriction h 5 (affinePoleDifferentialNumeratorOnOpen finiteEChart 4 W η))
  rw [← differential_affineSimplePoleOnOpen, ← affinePoleOnOpen_natural,
    ← affinePoleOnOpen_natural, ← differential_affineSimplePoleOnOpen]
  exact Holomorphic.HolomorphicPullback.pullback_differential _ _ 4 _

/-- The cleared numerator of the simple-pole differential takes values in
forms vanishing at the two actual singular points. -/
def witnessChartSimplePoleDifferential : N 4 ⟶ N₅ where
  app V := ModuleCat.ofHom ((dNumerator V.unop).codRestrict
    (vanishingFormsOnOpen 5 S V.unop) (dNumerator_condition V.unop))
  naturality V W h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    apply Subtype.ext
    exact dNumerator_natural (leOfHom h.unop) η

private def witnessChartRelativeMap : N₅ ⟶ P :=
  vanishingFormsInclusion 5 S ≫ chartPoleNumeratorRelativeMap finiteEChart 2

private theorem witnessChartSimplePoleDifferential_comp : witnessChartSimplePoleDifferential ≫
    witnessChartRelativeMap = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  change chartHolomorphicTopClass finiteEChart V.unop
    (affinePoleOnOpen finiteEChart 5 2 V.unop (affinePoleDifferentialNumeratorOnOpen finiteEChart 4 V.unop η)) = 0
  exact chartDoublePoleDifferential_relativeClass_eq_zero finiteEChart V.unop η

private abbrev D (x : X) := (TopCat.Presheaf.stalkFunctor C x).map witnessChartSimplePoleDifferential

/-- The ordinary local quotient of vanishing double-pole numerators by
simple-pole derivatives in the chart with both actual singular points. -/
abbrev WitnessChartPoleDifferentialQuotient (x : X) := cokernel (D x)

/-- The canonical relative Betti map descends to the cokernel of the actual
local simple-pole differential, before a filtered comparison is chosen. -/
def witnessChartPoleDifferentialQuotientToRelative (x : X) :
    WitnessChartPoleDifferentialQuotient x ⟶ TopCat.Presheaf.stalk P x :=
  cokernel.desc (D x) ((TopCat.Presheaf.stalkFunctor C x).map witnessChartRelativeMap) (by
    rw [← Functor.map_comp, witnessChartSimplePoleDifferential_comp, Functor.map_zero])

theorem witnessChartPoleDifferentialQuotientToRelative_π (x : X) :
    cokernel.π (D x) ≫ witnessChartPoleDifferentialQuotientToRelative x =
      (TopCat.Presheaf.stalkFunctor C x).map witnessChartRelativeMap :=
  cokernel.π_desc _ _ _

/-- Both of the compact witness's singularities lie in the pole chart. -/
def witnessPointInPoleChart : Fin 2 → AmbientModel :=
  ![witnessAffineToAmbientModel witnessPoint0Coordinates,
    witnessAffineToAmbientModel witnessPoint1Coordinates]

theorem witnessPointInPoleChart_eq (i : Fin 2) :
    compactWitnessAmbientSingularPoint i =
      ambientChartParametrization finiteEChart (witnessPointInPoleChart i) := by
  fin_cases i
  · exact (witnessAffine_chart_matches_embedding witnessAffinePoint0).symm
  · exact (witnessAffine_chart_matches_embedding witnessAffinePoint1).symm

/-- At either witness point, integration defines a map from the quotient
by simple-pole derivatives to the actual ordinary relative cochain stalk. -/
def witnessChartPoleDifferentialQuotientToCochainStalk (i : Fin 2) :
    WitnessChartPoleDifferentialQuotient (witnessPointInPoleChart i) ⟶
      WitnessRelativeCochainPointStalk i :=
  witnessChartPoleDifferentialQuotientToRelative (witnessPointInPoleChart i) ≫
    chartRelativeStalkToWitnessCochainStalk i finiteEChart (witnessPointInPoleChart i)
      (witnessPointInPoleChart_eq i)

/-- Evaluate a local numerator by first passing to its differential
quotient and then integrating in the actual ambient point stalk. -/
theorem witnessChartPoleDifferentialQuotientToCochainStalk_representative (i : Fin 2)
    (V : Opens X) (hV : witnessPointInPoleChart i ∈ V) (η : vanishingFormsOnOpen 5 S V) :
    witnessChartPoleDifferentialQuotientToCochainStalk i
      (cokernel.π (D (witnessPointInPoleChart i)) ((N₅.germ V (witnessPointInPoleChart i) hV) η)) =
    chartRelativeClassToWitnessCochainStalk i finiteEChart V
      ⟨witnessPointInPoleChart i, hV, (witnessPointInPoleChart_eq i).symm⟩
      (chartHolomorphicTopClass finiteEChart V (affinePoleOnOpen finiteEChart 5 2 V η.val)) := by
  let x := witnessPointInPoleChart i
  let e := witnessPointInPoleChart_eq i
  let γ := chartRelativeStalkToWitnessCochainStalk i finiteEChart x e
  have h :
      N₅.germ V x hV ≫ cokernel.π (D x) ≫ witnessChartPoleDifferentialQuotientToCochainStalk i =
        witnessChartRelativeMap.app (op V) ≫ chartRelativeClassToWitnessCochainStalk i finiteEChart V
          ⟨x, hV, e.symm⟩ := by
    change N₅.germ V x hV ≫ cokernel.π (D x) ≫
        (witnessChartPoleDifferentialQuotientToRelative x ≫ γ) = _
    rw [← Category.assoc (cokernel.π _) _ γ, witnessChartPoleDifferentialQuotientToRelative_π]
    rw [← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ, Category.assoc]
    rw [chartRelativeStalkToWitnessCochainStalk_germ]
  exact ConcreteCategory.congr_hom h η

private abbrev witnessPoleChartDomain := chartPreimageOpen finiteEChart ⊤

private theorem finiteESingularSet_subset_support :
    S ⊆ ambientChartParametrization finiteEChart ⁻¹' singularSupport := by
  rintro _ ⟨a, ha, rfl⟩
  change ambientChartParametrization finiteEChart (witnessAffineToAmbientModel a.val) ∈ singularSupport
  rw [witnessAffine_chart_matches_embedding]
  apply mem_image_of_mem
  rcases (show a = witnessAffinePoint0 ∨ a = witnessAffinePoint1 by
    simpa only [witnessAffineSingularPoints, mem_insert_iff, mem_singleton_iff] using ha) with rfl | rfl
  · simp [compactWitnessPoints, compactWitnessPoint0]
  · simp [compactWitnessPoints, compactWitnessPoint1]

private def witnessPoleChartNumerator (w : WitnessGlobalDoublePoleForms) :
    vanishingFormsOnOpen 5 S witnessPoleChartDomain :=
  let η := globalChartNumerator finiteEChart 5 2 singularSupport w
  ⟨η.val, fun _ h => η.property _ (finiteESingularSet_subset_support h)⟩

private theorem witnessPoleChartDomain_mem (i : Fin 2) : witnessPointInPoleChart i ∈ witnessPoleChartDomain :=
  trivial

/-- Restrict the actual global pole term to its class modulo local
simple-pole derivatives at either witness singularity. -/
def witnessGlobalPoleDifferentialQuotient (i : Fin 2) (w : WitnessPoleHypercohomology5) :
    WitnessChartPoleDifferentialQuotient (witnessPointInPoleChart i) :=
  cokernel.π (D (witnessPointInPoleChart i))
    (N₅.germ witnessPoleChartDomain _ (witnessPoleChartDomain_mem i)
      (witnessPoleChartNumerator (witnessPoleHypercohomologyForm w)))

set_option maxHeartbeats 1800000 in
/-- The new local quotient agrees on every actual global pole class with
its existing integration into compact relative cohomology and localization. -/
theorem witnessGlobalPoleDifferentialQuotient_natural (i : Fin 2) (w : WitnessPoleHypercohomology5) :
    witnessChartPoleDifferentialQuotientToCochainStalk i (witnessGlobalPoleDifferentialQuotient i w) =
      compactRelativeComplexPointCochainGerm i 6 (chartAmbientImage finiteEChart witnessPoleChartDomain)
        ⟨_, witnessPoleChartDomain_mem i, (witnessPointInPoleChart_eq i).symm⟩
        (ambientPoleToRelativeBetti w) := by
  let V := witnessPoleChartDomain
  let hV : compactWitnessAmbientSingularPoint i ∈ chartAmbientImage finiteEChart V :=
    ⟨_, witnessPoleChartDomain_mem i, (witnessPointInPoleChart_eq i).symm⟩
  let form := witnessPoleHypercohomologyForm w
  let η := witnessPoleChartNumerator form
  have hη : affinePoleOnOpen finiteEChart 5 2 V η.val = witnessDoublePoleChartForm finiteEChart V form :=
    (globalChartNumerator_fraction finiteEChart 5 2 singularSupport form).symm.trans
      (witnessDoublePoleChartForm_eq_polePullback finiteEChart V le_rfl form).symm
  have h := witnessChartPoleDifferentialQuotientToCochainStalk_representative i V (witnessPoleChartDomain_mem i) η
  refine h.trans ?_
  rw [hη]
  exact (witnessPoleCochainGerm_eq_chart i finiteEChart V hV w).symm

#print axioms witnessChartSimplePoleDifferential
#print axioms witnessChartPoleDifferentialQuotientToRelative
#print axioms witnessChartPoleDifferentialQuotientToRelative_π
#print axioms witnessChartPoleDifferentialQuotientToCochainStalk
#print axioms witnessChartPoleDifferentialQuotientToCochainStalk_representative
#print axioms witnessGlobalPoleDifferentialQuotient_natural

end

end MumfordUpstream.CubicAmbientTopology
