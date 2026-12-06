import MumfordUpstream.IntegralRationalCurveParameter
import MumfordUpstream.FiniteParameterCompactification

/-! A finite étale family of curves, with its varying endpoint over
the chosen target open and its other endpoint constant. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev CS := Over ProjectiveSpace.complexBase
def rationalCurveOpenInclusion {X : CS} (U : X.left.Opens) : Over.mk (U.ι ≫ X.hom) ⟶ X :=
  Over.homMk U.ι rfl

variable {L X : CS} [Flat L.hom] [IsProper L.hom] [LocallyOfFinitePresentation L.hom]
  {B : Has.Core.ProjectivePresentation (L ⨯ X)} {p : Polynomial ℚ}

/-- Over an open of the target, a closed integral parameter family can
be taken to be finite étale while retaining its evaluation at both
marked points and its parameter immersion. -/
theorem exists_finiteEtale_fixedEndpointFamily
    [IsIntegral X.left] [IsProper X.hom]
    (H : Loci.Core.HilbertHomLoci L X B 1 (fun _ => p))
    (u v : schemeComplexPoints L) (y : schemeComplexPoints X)
    (hDominant : IsDominant (fixedEndpointEvaluation H u v y).left) :
    ∃ (U : X.left.Opens) (T : CS) (π : T ⟶ Over.mk (U.ι ≫ X.hom))
      (k : T ⟶ H.hilbert ⨯ X) (F : T ⨯ L ⟶ X),
      genericPoint X.left ∈ U ∧ IsIntegral T.left ∧ IsFinite π.left ∧ Etale π.left ∧
      IsImmersion k.left ∧ k ≫ prod.snd = π ≫ rationalCurveOpenInclusion U ∧
      prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ u) ≫ F = π ≫ rationalCurveOpenInclusion U ∧
      prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ v) ≫ F = rationalCurveBaseMap T ≫ y := by
  obtain ⟨T, j, hT, F, hj, hGen, hDegree, hZero, hInf⟩ :=
    exists_integral_fixedEndpointFamily H u v y hDominant
  let : IsIntegral T.left := hT
  let E := fixedEndpointEvaluation H u v y
  let a := pullback.fst (evaluateUniversalMorphism H v 0) y
  let i := j ≫ a ≫ H.graphInclusion
  let f := j ≫ E
  let : IsOpenImmersion H.graphInclusion.left := H.graph_open
  let : IsClosedImmersion a.left := fixedEndpointInclusion_isClosedImmersion H v y
  let : IsClosedImmersion j.left := hj
  let : IsImmersion i.left := inferInstanceAs (IsImmersion (j.left ≫ a.left ≫ H.graphInclusion.left))
  let P := Classical.choice H.projective
  let : IsProper H.hilbert.hom := P.proper
  let : CompactSpace H.hilbert.left := QuasiCompact.compactSpace_of_compactSpace H.hilbert.hom
  let : IsLocallyNoetherian H.hilbert.left := P.locallyNoetherian
  let : IsNoetherian H.hilbert.left := {}
  let : NoetherianSpace T.left := i.left.isEmbedding.isInducing.noetherianSpace
  let : LocallyOfFiniteType i.left := inferInstance
  let : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian i.left
  let : IsNoetherian T.left := {}
  let Eη := f.left.residueFieldMap (genericPoint T.left)
  let : Algebra (X.left.residueField (f.left (genericPoint T.left)))
      (T.left.residueField (genericPoint T.left)) := Eη.hom.toAlgebra
  let : Module.Finite (X.left.residueField (f.left (genericPoint T.left)))
      (T.left.residueField (genericPoint T.left)) :=
    RingHom.finite_algebraMap.mp hDegree
  have hPos : 0 < f.left.residueDegree (genericPoint T.left) := Module.finrank_pos
  obtain ⟨D, m, U, hm, hmf, hU, hFinite, hEt, hContained⟩ :=
    exists_finite_parameterCompactification i f inferInstance hGen hPos
  let g := graphClosureEvaluation D
  let : IsIntegral (graphClosureOver D).left :=
    inferInstanceAs (IsIntegral (GenericPoint.reducedSupportScheme D))
  let V := g.left ⁻¹ᵁ U
  let W : CS := Over.mk (V.ι ≫ (graphClosureOver D).hom)
  let mW : W ⟶ graphClosureOver D := Over.homMk V.ι rfl
  let π : W ⟶ Over.mk (U.ι ≫ X.hom) := Over.homMk (g.left ∣_ U) (by
    change (g.left ∣_ U) ≫ U.ι ≫ X.hom = V.ι ≫ (graphClosureOver D).hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, g.w])
  have hπ : π ≫ rationalCurveOpenInclusion U = mW ≫ g :=
    Over.OverMorphism.ext (morphismRestrict_ι g.left U)
  let : IsOpenImmersion m.left := hm
  have hRange : Set.range V.ι ⊆ Set.range m.left := by
    rintro _ ⟨x, rfl⟩
    exact hContained x.property
  let l : W ⟶ T := Over.homMk (IsOpenImmersion.lift m.left V.ι hRange) (by
    rw [← m.w, ← Category.assoc, IsOpenImmersion.lift_fac]
    rfl)
  have hl : l ≫ m = mW := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  let k := mW ≫ (Over.homMk (GenericPoint.reducedSupportι D) rfl : _ ⟶ H.hilbert ⨯ X)
  let G := prod.map l (𝟙 L) ≫ F
  have hmfLeft : m.left ≫ g.left = f.left := congrArg Over.Hom.left hmf
  have hV : genericPoint (GenericPoint.reducedSupportScheme D) ∈ V := by
    change g.left (genericPoint (graphClosureOver D).left) ∈ U
    rw [← genericPoint_eq_of_isOpenImmersion m.left, ← Scheme.Hom.comp_apply, hmfLeft]
    exact hGen.symm ▸ hU
  let : Nonempty W.left := ⟨⟨_, hV⟩⟩
  let : IsIntegral W.left := isIntegral_of_isOpenImmersion V.ι
  have hImm : IsImmersion k.left := inferInstanceAs
    (IsImmersion (V.ι ≫ GenericPoint.reducedSupportι D))
  have hBase : l ≫ rationalCurveBaseMap T = rationalCurveBaseMap W :=
    Over.OverMorphism.ext l.w
  have hSec (r : schemeComplexPoints L) :
      prod.lift (𝟙 W) (rationalCurveBaseMap W ≫ r) ≫ prod.map l (𝟙 L) =
        l ≫ prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ r) := by
    apply prod.hom_ext
    · simp [prod.map_fst]
    · simp only [Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc, Category.comp_id]
      rw [← Category.assoc, hBase]
  have hmap (r : schemeComplexPoints L) :
      prod.lift (𝟙 W) (rationalCurveBaseMap W ≫ r) ≫ G =
        l ≫ prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ r) ≫ F := by
    rw [← Category.assoc, ← Category.assoc, hSec]
  refine ⟨U, W, π, k, G, hU, inferInstance, hFinite, hEt, hImm, ?_, ?_, ?_⟩
  · rw [hπ]
    exact Category.assoc _ _ _
  · rw [hmap u, hZero]
    change l ≫ f = π ≫ rationalCurveOpenInclusion U
    rw [← hmf, ← Category.assoc, hl, hπ]
  · rw [hmap v, hInf, ← Category.assoc]
    exact congrArg (fun z => z ≫ y) hBase

#print axioms exists_finiteEtale_fixedEndpointFamily

end
end Mumford.Betti
