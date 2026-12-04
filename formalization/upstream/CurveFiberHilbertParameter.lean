import MumfordUpstream.CurveProjectiveHilbertFamilies
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.CanonicalFiberPolynomial
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.Existence

/-! Actual closed subschemes selected on a complex fibre lie on one of
the projective parameter schemes, with their intrinsic Hilbert polynomial. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.CanonicalFiberPolynomial.GradedHilbert
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open Mumford.GenericMultisection
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The intrinsic Hilbert polynomial at a complex point is the fibre
polynomial of the same closed subscheme under every field extension. -/
theorem exists_complexFiber_hilbertPolynomial {S : Scheme.{0}} {X : Over S}
    (B : Has.Core.ProjectivePresentation X) (x : Spec (.of ℂ) ⟶ S)
    (F : Hilbert.Functor.Family X (Over.mk x)) :
    ∃ P : Polynomial ℚ, Has.Core.HasFiberHilbertPolynomial B F P := by
  let G := Hilbert.ClosedAmbientMap.pushforwardFamily B.closedAmbientEmbedding F
  let I := Affine.IntrinsicHomogeneousCoordinates.GradedHilbert.affineNativeHomogeneousIdeal B.dimension x G
  let p : PrimeSpectrum ℂ := ⊥
  let J := Projective.Saturation.GradedHilbert.projectiveSaturation
    (Graded.BaseChange.GradedHilbert.extendedHomogeneousIdeal (S := p.asIdeal.ResidueField) I)
  obtain ⟨P,hP⟩ := Hilbert.Existence.GradedHilbert.exists_hilbertPolynomial J
  have hG : CanonicalFiberHilbertPolynomial G P :=
    canonicalFiberHilbertPolynomial_of_noetherian_affine_residues x G P (by
      intro q
      obtain rfl : q = p := Subsingleton.elim _ _
      exact hP)
  exact ⟨P,(Closed.AmbientFiberPolynomial.Core.hasFiberHilbertPolynomial_closedAmbient_iff B F P).mp
    hG.hasFiberHilbertPolynomial⟩

/-- The native universal subscheme on the corresponding Hilbert scheme
restricts to the originally chosen closed family at the complex point. -/
theorem exists_complexFiber_hilbertClassifyingMorphism {S : Scheme.{0}} [IsLocallyNoetherian S]
    {X : Over S} (B : Has.Core.ProjectivePresentation X) (x : Spec (.of ℂ) ⟶ S)
    (F : Hilbert.Functor.Family X (Over.mk x)) :
    ∃ (P : Polynomial ℚ) (a : Over.mk x ⟶ (projectiveHilbertFamily B P).parameter),
      Hilbert.Functor.pullbackFamily X a (projectiveHilbertFamily B P).universal = F := by
  obtain ⟨P,hP⟩ := exists_complexFiber_hilbertPolynomial B x F
  obtain ⟨a,ha⟩ := (projectiveHilbertFamily B P).exists_classifying_morphism F hP
  exact ⟨P,a,ha⟩

private abbrev ParameterLine := Spec (.of ℂ[X])

private def evaluatedPoint (z : ℂ) : Spec (.of ℂ) ⟶ ParameterLine :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))

/-- At a very general complex fibre, the actual classifying point of
every closed subscheme lies on a component dominating the parameter line.
That component supplies a finite étale multisection after shrinking the line. -/
theorem exists_complexFiber_dominatingHilbertMultisection
    {X : Over ParameterLine} (B : Has.Core.ProjectivePresentation X) (g : ℂ[X]) (hg : g ≠ 0) :
    ∃ z : ℂ, g.eval z ≠ 0 ∧ ∀ F : Hilbert.Functor.Family X (Over.mk (evaluatedPoint z)),
      ∃ (P : Polynomial ℚ) (a : Over.mk (evaluatedPoint z) ⟶ (projectiveHilbertFamily B P).parameter)
        (D : (projectiveHilbertFamily B P).Components),
        a.left (⊥ : PrimeSpectrum ℂ) ∈ D.val ∧
        Hilbert.Functor.pullbackFamily X a (projectiveHilbertFamily B P).universal = F ∧
        ∃ (T : IrreducibleCloseds (reducedSupportScheme ((projectiveHilbertFamily B P).componentSupport D)))
          (W : ParameterLine.Opens), genericPoint ParameterLine ∈ W ∧
          IsFinite ((reducedSupportι T ≫ (projectiveHilbertFamily B P).componentMap D) ∣_ W) ∧
          Etale ((reducedSupportι T ≫ (projectiveHilbertFamily B P).componentMap D) ∣_ W) ∧
          Function.Surjective ((reducedSupportι T ≫ (projectiveHilbertFamily B P).componentMap D) ∣_ W) := by
  obtain ⟨z,hz,hDom⟩ := exists_only_dominating_projectiveHilbertComponents B g hg
  refine ⟨z,hz,fun F => ?_⟩
  obtain ⟨P,a,ha⟩ := exists_complexFiber_hilbertClassifyingMorphism B (evaluatedPoint z) F
  let C := projectiveHilbertFamily B P
  let p := a.left (⊥ : PrimeSpectrum ℂ)
  have hp : p ∈ ⋃₀ irreducibleComponents C.parameter.left := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨Z,hZ,hpZ⟩ := Set.mem_sUnion.mp hp
  let D : C.Components := ⟨Z,hZ⟩
  have hpD : p ∈ Set.range (reducedSupportι (C.componentSupport D)) := by
    rw [range_reducedSupportι]
    exact hpZ
  obtain ⟨u,hu⟩ := hpD
  have hpar : C.parameter.hom p = complexParameter z := by
    have h₀ := congrArg (fun f : Spec (.of ℂ) ⟶ ParameterLine => f (⊥ : PrimeSpectrum ℂ)) a.w
    exact h₀
  have hd : genericPoint ParameterLine ∈ Set.range (C.componentMap D) :=
    hDom P D ⟨u,by exact (congrArg C.parameter.hom hu).trans hpar⟩
  exact ⟨P,a,D,hpZ,ha,exists_hilbert_component_multisection (B := B) C
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) D hd⟩

#print axioms exists_complexFiber_hilbertPolynomial
#print axioms exists_complexFiber_hilbertClassifyingMorphism
#print axioms exists_complexFiber_dominatingHilbertMultisection

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
