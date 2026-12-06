import MumfordUpstream.PolynomialFlatFibreFundamentalCycle
import MumfordUpstream.FlatComponentDominance
import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.FiberOrdinaryClass

/-! Ordinary Betti restriction of the native fundamental class of a
flat closed family agrees with the class of its scheme-theoretic fibre. -/

namespace MumfordUpstream.PolynomialFlatFibreBettiClass

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace IsLocalRing
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.PolynomialFibrePrincipalOpen MumfordUpstream.PolynomialFlatFibreStalk
open MumfordUpstream.PolynomialFlatFibreCycleCoefficients MumfordUpstream.PolynomialFlatFibreFundamentalCycle
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass.BundleCycles
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.SectionEvaluation.Constructions
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

private abbrev Line := Spec (.of ℂ[X])
private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev dfdim {X : CS} [IsIntegral X.left] :=
  Betti.AffineDimension.Realization.functionFieldDifferentialDimension X.hom
private abbrev dim {X : CS} [IsIntegral X.left] :=
  TranscendenceDimension.schemeTranscendenceDimension X.hom

private theorem global_nonzero_of_germ_unit {Q : Scheme} [IsIntegral Q]
    (w : Q) (a : Γ(Q, ⊤)) (hu : IsUnit (Q.presheaf.germ ⊤ w (by trivial) a)) :
    Q.germToFunctionField ⊤ a ≠ 0 := by
  have hh := Scheme.algebraMap_germ_eq_germToFunctionField Q (x := w)
    (show w ∈ (⊤ : Q.Opens) from trivial) a
  exact hh ▸ (hu.map (algebraMap (Q.presheaf.stalk w) Q.functionField)).ne_zero

private theorem support_section_nonzero {Y Z : Scheme} [IsNoetherian Z]
    (j : Y ⟶ Z) (f : Z ⟶ Line) [Flat (j ≫ f)] (c : ℂ) (D : irreducibleComponents Y) :
    Principal.CartierCycle.BundleCycles.supportRegularFunction (f.appTop (equation c)) (totalSupport j D) ≠ 0 := by
  let W := totalSupport j D
  let Q := reducedSupportScheme W
  let w := genericPoint Q
  have he : reducedSupportι W w =
      j (FiberFundamentalCycle.BundleCycles.componentGenericPoint Y D) :=
    (reducedSupport_genericPoint_eq W).trans (irreducibleSetEquivPoints.apply_symm_apply _)
  have hη : (reducedSupportι W ≫ f) w = genericPoint Line := by
    change f (reducedSupportι W w) = _
    rw [he]
    exact FlatComponentDominance.componentGenericPoint_image (j ≫ f) D
  have hne : genericPoint Line ≠ Affine.ParameterFiber.point ℂ c := by
    intro h
    have hm := (Affine.ParameterFiber.mem_iff ℂ (genericPoint Line) c).mpr h
    rw [genericPoint_eq_bot_of_affine] at hm
    exact Polynomial.X_sub_C_ne_zero c hm
  have hu : IsUnit (Affine.ParameterFiber.germ ℂ (reducedSupportι W ≫ f) w c) := by
    by_contra h
    apply hne
    rw [← hη, ← Affine.ParameterFiber.germ_mem_maximalIdeal]
    exact h
  change Q.germToFunctionField ⊤ ((reducedSupportι W).appTop (f.appTop (equation c))) ≠ 0
  apply global_nonzero_of_germ_unit w
  rwa [germ_eq_global, Scheme.Hom.comp_appTop] at hu

variable {X F : CS} [IsIntegral X.left] [IsNoetherian X.left] [Smooth X.hom]
  [MetrizableSpace (schemeComplexPoints X)]
  [IsIntegral F.left] [IsNoetherian F.left] [Smooth F.hom] [MetrizableSpace (schemeComplexPoints F)]
  (I : X.left.IdealSheafData) [IsNoetherian I.subscheme]
  (f : X.left ⟶ Line) [Flat f] [Flat (I.subschemeι ≫ f)]
  {c : ℂ} (i : F ⟶ X) (h : IsPullback i.left F.hom f (evalPoint c))
  [IsNoetherian (I.comap i.left).subscheme]

include h in
theorem principal_fibre_class (d p : ℕ) (hn : (d + 1) + p = dim (X := X))
    (hd : d + p = dim (X := F)) (hδ : dfdim (X := F) + 1 = dfdim (X := X))
    (hbound : ∀ C : irreducibleComponents (I.comap i.left).subscheme,
      SupportDimension.supportTranscendenceDimension
        (irreducibleSetEquivPoints.symm (componentPoint F (I.comap i.left) C)) F.hom ≤ d) :
    Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) i
      (schemeGradedAbsoluteCycleClass X (d + 1) p hn (subschemeCycle X I (d + 1))) =
      schemeGradedAbsoluteCycleClass F d p hd (subschemeCycle F (I.comap i.left) d) := by
  classical
  let : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  let : IsClosedImmersion i.left := MorphismProperty.of_isPullback h.flip inferInstance
  let a := f.appTop (equation c)
  have hzero : Set.range i.left = (X.left.basicOpen a : Set X.left)ᶜ := fibre_range h
  have hl (x : schemeComplexPoints F) : ∃ (U : X.left.Opens), IsAffineOpen U ∧
      schemeComplexPoints.map i x ∈ analyticOpen X U ∧
      RingHom.ker (i.left.app U).hom = Ideal.span (Set.singleton (X.left.presheaf.map
        (homOfLE (show U ≤ ⊤ from le_top)).op a)) := by
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top (schemeComplexPoints.underlying (schemeComplexPoints.map i x)))
    exact ⟨U, hU, hx, fibre_kernel_on_affine h ⟨U, hU⟩⟩
  rw [← principal_fibre_cycle I f i h d hbound]
  let A := schemeGradedAbsoluteCycleClass X (d + 1) p hn
  let B := schemeGradedAbsoluteCycleClass F d p hd
  let u := (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (2 * p) i).hom
  change u (A (subschemeCycle X I (d + 1))) =
    B (Finsupp.linearCombination ℚ (principalFibreCycle i a d)
      (subschemeCycle X I (d + 1)))
  unfold subschemeCycle
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro D _
  unfold componentCycle
  split_ifs with hD
  · rw [Finsupp.linearCombination_single, map_smul, schemeGradedAbsoluteCycleClass_single, map_smul]
    apply congrArg (componentMultiplicity X I D • ·)
    exact Principal.FiberOrdinaryClass.BundleCycles.principalFiber_absoluteClass_pullback i a d p
      ⟨componentPoint X I D, hD⟩ hd hzero hδ hl (support_section_nonzero I.subschemeι f c D)
  · simp only [map_zero]

#print axioms principal_fibre_class

end
end MumfordUpstream.PolynomialFlatFibreBettiClass
