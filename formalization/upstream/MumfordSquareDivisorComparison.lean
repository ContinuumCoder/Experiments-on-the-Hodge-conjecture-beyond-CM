import MumfordUpstream.MumfordSquareDivisorSpan
import MumfordUpstream.SquareDivisorKunneth

/-! # The two possible divisor products in the middle Künneth component -/

namespace Mumford.MumfordSquare

noncomputable section

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Products.CupCohomology Cohomology.Singular.Functor
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.ExternalCupKoszul Mumford.ActualDivisorSquare Mumford.GeometricCorrespondences
open Module
open scoped TensorProduct

private abbrev P (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver
private abbrev X (A : AbelianVariety) := TopCat.of (P A × P A)

/-- Pullback along the homeomorphism from ordered points to points of the scheme product. -/
def squarePairPullback (A : AbelianVariety) (n : ℕ) :
    (square A).rationalCohomology n →ₗ[ℚ] Betti (X A) n :=
  (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (nativeSquarePointIso A).hom n).hom

theorem squarePairPullback_evenCup (A : AbelianVariety)
    (x y : (square A).rationalCohomology 2) :
    squarePairPullback A 4 (evenCup (square A) 1 1 x y) =
      singularCohomologyCup (X A) 2 2 (squarePairPullback A 2 x) (squarePairPullback A 2 y) :=
  Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback
    (nativeSquarePointIso A).hom 2 2 x y

private theorem evenCup_comm (A : AbelianVariety) (x y : (square A).rationalCohomology 2) :
    evenCup (square A) 1 1 x y = evenCup (square A) 1 1 y x := by
  let Y := Betti.Scheme.schemePointSpace (square A).toOver
  have h := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    Y (p := 2) (q := 2) x y
  change singularCohomologyCup Y 2 2 x y = (-1 : ℚ) ^ (2 * 2) • singularCohomologyCup Y 2 2 y x at h
  norm_num at h
  exact h

private theorem nativeSquareProjector22_cup (A : AbelianVariety) (x y : (square A).rationalCohomology 2) :
    nativeSquareProjector22 A (evenCup (square A) 1 1 x y) =
      nativeSquareExternal22 A (abelianKunnethProjection22 A
        (singularCohomologyCup (X A) 2 2 (squarePairPullback A 2 x) (squarePairPullback A 2 y))) := by
  change nativeSquareExternal22 A (abelianKunnethProjection22 A
    (squarePairPullback A 4 (evenCup (square A) 1 1 x y))) = _
  rw [squarePairPullback_evenCup]

/-- Once the degree-two dimension is bounded by three, the two polarization
pullbacks and the mixed class span all rational degree-two Hodge classes.
Their independence uses the actual three Künneth components. -/
theorem square_hodgeTwo_mem_span_of_finrank_le (A : AbelianVariety)
    (hdim : Module.finrank ℚ ((square A).rationalHodgeClasses 1) ≤ 3)
    (η : A.variety.rationalCohomology 2) (hη : η ≠ 0)
    (m : A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1) (hm : m ≠ 0)
    (l c r : (square A).rationalCohomology 2)
    (hl : squarePairPullback A 2 l = singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (TopCat.prodFst : X A ⟶ P A) 2 η)
    (hc : squarePairPullback A 2 c = externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 1 1 m)
    (hr : squarePairPullback A 2 r = singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (TopCat.prodSnd : X A ⟶ P A) 2 η)
    (hlH : (square A).IsRationalHodgeClass 1 l) (hcH : (square A).IsRationalHodgeClass 1 c)
    (hrH : (square A).IsRationalHodgeClass 1 r) :
    ∀ x, (square A).IsRationalHodgeClass 1 x → x ∈ Submodule.span ℚ {l, c, r} := by
  letI := abelian_homology_finite A
  letI : FiniteDimensional ℚ ((square A).rationalCohomology 2) :=
    Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite (square A) 2
  let w : Fin 3 → (square A).rationalCohomology 2 := ![l, c, r]
  have heq : squarePairPullback A 2 ∘ w =
      ![singularCohomologyPullback (ModuleCat.of ℚ ℚ) (TopCat.prodFst : X A ⟶ P A) 2 η,
        externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 1 1 m,
        singularCohomologyPullback (ModuleCat.of ℚ ℚ) (TopCat.prodSnd : X A ⟶ P A) 2 η] := by
    funext i
    fin_cases i
    · exact hl
    · exact hc
    · exact hr
  have hind : LinearIndependent ℚ w := by
    apply LinearIndependent.of_comp (squarePairPullback A 2)
    rw [heq]
    exact SquareDivisorKunneth.linearIndependent_axis_mixed_axis (P A) (P A) η η hη hη m hm
  have hset : Set.range w = {l, c, r} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [w]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
  have hle : Submodule.span ℚ (Set.range w) ≤ (square A).rationalHodgeClasses 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply ((square A).mem_rationalHodgeClasses 1 _).2
    fin_cases i
    · exact hlH
    · exact hcH
    · exact hrH
  have hdim' : Module.finrank ℚ ((square A).rationalHodgeClasses 1) ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range w)) := by
    rw [finrank_span_eq_card hind]
    simpa using hdim
  intro x hx
  rw [← hset, Submodule.eq_of_le_of_finrank_le hle hdim']
  exact ((square A).mem_rationalHodgeClasses 1 x).2 hx

/-- In the scheme product the only tests are the product of the two
polarization pullbacks and the square of the mixed class. -/
theorem projected_squareDivisorProducts_of_two_classes {K : Type*} [Field K] [Algebra ℚ K]
    (A : AbelianVariety) (η : A.variety.rationalCohomology 2)
    (m : A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1)
    (l c r : (square A).rationalCohomology 2)
    (hl : squarePairPullback A 2 l = singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (TopCat.prodFst : X A ⟶ P A) 2 η)
    (hc : squarePairPullback A 2 c = externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 1 1 m)
    (hr : squarePairPullback A 2 r = singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (TopCat.prodSnd : X A ⟶ P A) 2 η)
    (hs : ∀ x, (square A).IsRationalHodgeClass 1 x → x ∈ Submodule.span ℚ {l, c, r})
    (T : Submodule K (K ⊗[ℚ] (square A).rationalCohomology 4))
    (haxes : (1 : K) ⊗ₜ[ℚ] nativeSquareExternal22 A (η ⊗ₜ[ℚ] η) ∈ T)
    (hmixed : (nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 c c) ∈ T)
    (z : (square A).rationalCohomology 4) (hz : z ∈ squareDivisorProducts A) :
    (nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] z) ∈ T := by
  letI := abelian_homology_finite A
  have hll : nativeSquareProjector22 A (evenCup (square A) 1 1 l l) = 0 := by
    rw [nativeSquareProjector22_cup, hl, abelianKunnethProjection22,
      SquareDivisorKunneth.projection22_two_left, map_zero]
  have hlc : nativeSquareProjector22 A (evenCup (square A) 1 1 l c) = 0 := by
    rw [nativeSquareProjector22_cup, hl, hc, abelianKunnethProjection22,
      SquareDivisorKunneth.projection22_left_mixed, map_zero]
  have hlr : nativeSquareProjector22 A (evenCup (square A) 1 1 l r) =
      nativeSquareExternal22 A (η ⊗ₜ[ℚ] η) := by
    rw [nativeSquareProjector22_cup, hl, hr, abelianKunnethProjection22,
      SquareDivisorKunneth.projection22_left_right]
  have hcr : nativeSquareProjector22 A (evenCup (square A) 1 1 c r) = 0 := by
    rw [nativeSquareProjector22_cup, hc, hr, abelianKunnethProjection22,
      SquareDivisorKunneth.projection22_mixed_right, map_zero]
  have hrr : nativeSquareProjector22 A (evenCup (square A) 1 1 r r) = 0 := by
    rw [nativeSquareProjector22_cup, hr, abelianKunnethProjection22,
      SquareDivisorKunneth.projection22_two_right, map_zero]
  refine projected_squareDivisorProducts_of_generators A {l, c, r} T hs ?_ z hz
  intro x hx y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with h | h | h <;> subst x <;> rcases hy with h | h | h <;> subst y
  · rw [LinearMap.baseChange_tmul, hll, TensorProduct.tmul_zero]
    exact T.zero_mem
  · rw [LinearMap.baseChange_tmul, hlc, TensorProduct.tmul_zero]
    exact T.zero_mem
  · rw [LinearMap.baseChange_tmul, hlr]
    exact haxes
  · rw [evenCup_comm A c l, LinearMap.baseChange_tmul, hlc, TensorProduct.tmul_zero]
    exact T.zero_mem
  · exact hmixed
  · rw [LinearMap.baseChange_tmul, hcr, TensorProduct.tmul_zero]
    exact T.zero_mem
  · rw [evenCup_comm A r l, LinearMap.baseChange_tmul, hlr]
    exact haxes
  · rw [evenCup_comm A r c, LinearMap.baseChange_tmul, hcr, TensorProduct.tmul_zero]
    exact T.zero_mem
  · rw [LinearMap.baseChange_tmul, hrr, TensorProduct.tmul_zero]
    exact T.zero_mem

#print axioms projected_squareDivisorProducts_of_two_classes
#print axioms square_hodgeTwo_mem_span_of_finrank_le

end

end Mumford.MumfordSquare
