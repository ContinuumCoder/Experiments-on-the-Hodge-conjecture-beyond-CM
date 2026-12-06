import MumfordUpstream.AffineCountableAvoidance
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemeAffineCover
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointUnderlying
import OAI.AlgebraicGeometry.Foundations.Scheme.AffineSectionFiniteType

/-! A countable family of nondominant parameter maps cannot cover the
complex points of a nonempty open in an integral complex scheme. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev ComplexScheme := Over ProjectiveSpace.complexBase

/-- A nonempty open of an integral complex scheme locally of finite
type has a complex point outside any countable family of proper closed
sets. The lifted point is taken in one native affine chart. -/
theorem exists_complexPoint_open_outside_countable_closed_family (X : ComplexScheme)
    [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] {ι : Type} [Countable ι]
    (U : X.left.Opens) (hU : U ≠ ⊥)
    (Z : ι → Set X.left) (hClosed : ∀ i, IsClosed (Z i)) (hProper : ∀ i, Z i ≠ Set.univ) :
    ∃ x : schemeComplexPoints X, schemeComplexPoints.underlying x ∈ U ∧
      ∀ i, schemeComplexPoints.underlying x ∉ Z i := by
  classical
  obtain ⟨x₀, hx₀⟩ := (U.ne_bot_iff_nonempty).mp hU
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx₀
  let A := schemeComplexPoints.affineOpenAlgebra X V
  let : Algebra.FiniteType ℂ A := AffineSectionFiniteType.specSectionScalarAlgebra_finiteType X.hom V hV
  let : Nonempty V := ⟨⟨x₀, hxV⟩⟩
  let : IsDomain A := by
    change IsDomain Γ(X.left, V)
    infer_instance
  let f := schemeComplexPoints.affineOpenSchemeMap X V hV
  have hRange : Set.range f.left = (V : Set X.left) := hV.range_fromSpec
  have hDense : Dense (Set.range f.left) := hRange.symm ▸ V.isOpen.dense ⟨x₀, hxV⟩
  let S (i : ι) : Set (PrimeSpectrum A) := f.left ⁻¹' Z i
  have hSClosed (i : ι) : IsClosed (S i) := (hClosed i).preimage f.left.continuous
  have hSProper (i : ι) : S i ≠ Set.univ := by
    intro he
    have hsub : Set.range f.left ⊆ Z i := by
      rintro _ ⟨z, rfl⟩
      exact (Set.eq_univ_iff_forall.mp he) z
    have hc := closure_minimal hsub (hClosed i)
    rw [hDense.closure_eq] at hc
    exact hProper i (Set.Subset.antisymm (Set.subset_univ _) hc)
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨χ, hχ⟩ :=
    exists_algHom_outside_countable_closed_family (k := ℂ) (A := A) S hSClosed hSProper
  let x := schemeComplexPoints.affineOpenPointMap X V hV χ
  let q : PrimeSpectrum A := ⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime χ.toRingHom⟩
  have hx : schemeComplexPoints.underlying x = f.left q :=
    schemeComplexPoints.underlying_affinePointMap A f χ
  refine ⟨x, hVU ?_, fun i hi => hχ i ?_⟩
  · have hmem : schemeComplexPoints.underlying x ∈ Set.range f.left := ⟨q, hx.symm⟩
    exact (congrArg (fun W : Set X.left => schemeComplexPoints.underlying x ∈ W) hRange).mp hmem
  · change f.left q ∈ Z i
    exact hx ▸ hi

/-- If countably many evaluation maps cover the complex points of a
nonempty open, at least one evaluation is dominant. -/
theorem exists_dominant_of_countable_complexPoint_cover (X : ComplexScheme)
    [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] {ι : Type} [Countable ι]
    (Y : ι → ComplexScheme) (f : ∀ i, Y i ⟶ X) (U : X.left.Opens) (hU : U ≠ ⊥)
    (hCover : ∀ x : schemeComplexPoints X, schemeComplexPoints.underlying x ∈ U →
      ∃ (i : ι) (y : schemeComplexPoints (Y i)), schemeComplexPoints.map (f i) y = x) :
    ∃ i, IsDominant (f i).left := by
  classical
  by_contra h
  let Z (i : ι) := closure (Set.range (f i).left)
  have hProper (i : ι) : Z i ≠ Set.univ := by
    intro he
    exact h ⟨i, ⟨dense_iff_closure_eq.mpr he⟩⟩
  obtain ⟨x, hx, hOut⟩ := exists_complexPoint_open_outside_countable_closed_family
    X U hU Z (fun _ => isClosed_closure) hProper
  obtain ⟨i, y, hy⟩ := hCover x hx
  apply hOut i
  apply subset_closure
  exact ⟨schemeComplexPoints.underlying y,
    (schemeComplexPoints.underlying_map (f i) y).symm.trans
      (congrArg schemeComplexPoints.underlying hy)⟩

#print axioms exists_complexPoint_open_outside_countable_closed_family
#print axioms exists_dominant_of_countable_complexPoint_cover

end
end Mumford.Betti
