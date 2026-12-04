import Mumford.ExteriorSquareInvariantBlocks
import Mumford.SpanScalarDescent
import MumfordUpstream.HodgeClosureBaseChange
import MumfordUpstream.AbelianPowerBasis
import MumfordUpstream.AbelianPowerHodgeGroup
import MumfordUpstream.MumfordSquare
import MumfordUpstream.SquareKunnethProjector

/-! # Degree-two Hodge classes on the actual abelian square -/

namespace Mumford.MumfordSquare

open Module Mumford.HodgeCircle Mumford.ExteriorTensor Mumford.IntertwinerDescent
open Mumford.AbelianPowerHodge
open Mumford.ExteriorSquare (HodgeOne CupComparison)
open Mumford.PowerTensorCoordinates Mumford.BalancedInvariants
open Mumford.ActualDivisorSquare Mumford.GeometricCorrespondences
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096

variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

omit [FiniteDimensional ℚ K] in
private theorem exteriorTwo_fixes_hodge (e : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {H : HodgeOne (abelianProduct A A)} (C : CupComparison (abelianProduct A A) H)
    (b₀ : Basis ι ℚ ((square A).rationalCohomology 1))
    (T : Module.End K (extendedH1 K (abelianProduct A A)))
    (S : extendedH1 ℂ (abelianProduct A A) ≃ₗ[ℂ] extendedH1 ℂ (abelianProduct A A))
    (hS : ∀ x, extendCoefficients e _ (T x) = S (extendCoefficients e _ x))
    (hgroupS : S ∈ rationalAlgebraicHodgeGroup H b₀)
    (a : (square A).rationalCohomology 2) (ha : (square A).IsRationalHodgeClass 1 a) :
    let L := abelianScalarExterior (K := K) C 2 b₀
    exteriorPower.map 2 T (L.symm ((1 : K) ⊗ₜ[ℚ] a)) = L.symm ((1 : K) ⊗ₜ[ℚ] a) := by
  let L := abelianScalarExterior (K := K) C 2 b₀
  have h := splitAction_fixes_hodge_of_algebraic_group C b₀ e T S hS hgroupS 1 a ha
  apply L.injective
  exact h.trans (L.apply_symm_apply _).symm

set_option maxHeartbeats 800000 in
/-- Once the two pullbacks and the mixed polarization have their verified
degree-two blocks, they span the actual degree-two rational Hodge classes. -/
theorem square_hodgeTwo_mem_span_polarizations (e : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {H : HodgeOne (abelianProduct A A)} (C : CupComparison (abelianProduct A A) H)
    (b₀ : Basis ι ℚ ((square A).rationalCohomology 1))
    (b : Basis (Fin 2 × FactorWord) K (extendedH1 K (abelianProduct A A)))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ (abelianProduct A A) ≃ₗ[ℂ] extendedH1 ℂ (abelianProduct A A),
        (∀ x, extendCoefficients e _ (factorwiseAction b M x) = S (extendCoefficients e _ x)) ∧
          S ∈ rationalAlgebraicHodgeGroup H b₀)
    (p₀ p₁ p₂ : (square A).rationalCohomology 2)
    (s₀ s₁ s₂ : K) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₀ : ∀ i j : Fin 2, exteriorTwoBlock b ((abelianScalarExterior C 2 b₀).symm ((1 : K) ⊗ₜ[ℚ] p₀)) i j =
      if i = 0 ∧ j = 0 then s₀ • gramMatrix else 0)
    (h₁ : ∀ i j : Fin 2, exteriorTwoBlock b ((abelianScalarExterior C 2 b₀).symm ((1 : K) ⊗ₜ[ℚ] p₁)) i j =
      if i ≠ j then s₁ • gramMatrix else 0)
    (h₂ : ∀ i j : Fin 2, exteriorTwoBlock b ((abelianScalarExterior C 2 b₀).symm ((1 : K) ⊗ₜ[ℚ] p₂)) i j =
      if i = 1 ∧ j = 1 then s₂ • gramMatrix else 0)
    (a : (square A).rationalCohomology 2) (ha : (square A).IsRationalHodgeClass 1 a) :
    a ∈ Submodule.span ℚ {p₀, p₁, p₂} := by
  let T := abelianScalarExterior (K := K) C 2 b₀
  let w := T.symm ((1 : K) ⊗ₜ[ℚ] a)
  let v (x : (square A).rationalCohomology 2) := T.symm ((1 : K) ⊗ₜ[ℚ] x)
  let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hw (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (hM : ∀ l, (M l).det = 1) :
      exteriorPower.map 2 (factorwiseAction b M) w = w := by
    obtain ⟨S, hS, hgroupS⟩ := hgroup M hM
    exact exteriorTwo_fixes_hodge e A C b₀ (factorwiseAction b M) S hS hgroupS a ha
  have hs := fixed_exterior_two_mem_span_polarizations b w (v p₀) (v p₁) (v p₂) hw s₀ s₁ s₂
    hs₀ hs₁ hs₂ h₀ h₁ h₂
  have hm : T w ∈ (Submodule.span K {v p₀, v p₁, v p₂}).map T.toLinearMap := ⟨w, hs, rfl⟩
  rw [Submodule.map_span] at hm
  apply mem_rationalSpan_of_tmul_mem_span (K := K)
  have hv : v '' {p₀, p₁, p₂} = {v p₀, v p₁, v p₂} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [← hv, Set.image_image] at hm
  simpa only [w, v, LinearEquiv.coe_coe, T.apply_symm_apply] using hm

omit [FiniteDimensional ℚ K] in
/-- A split diagonal action of the three factors bounds the dimension of
the actual rational degree-two Hodge classes on the square by three. -/
theorem square_hodgeTwo_finrank_le_three (e : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {H : HodgeOne (abelianProduct A A)} (C : CupComparison (abelianProduct A A) H)
    (b₀ : Basis ι ℚ ((square A).rationalCohomology 1))
    (b : Basis (Fin 2 × FactorWord) K (extendedH1 K (abelianProduct A A)))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ (abelianProduct A A) ≃ₗ[ℂ] extendedH1 ℂ (abelianProduct A A),
        (∀ x, extendCoefficients e _ (factorwiseAction b M x) = S (extendCoefficients e _ x)) ∧
          S ∈ rationalAlgebraicHodgeGroup H b₀) :
    Module.finrank ℚ ((square A).rationalHodgeClasses 1) ≤ 3 := by
  let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let D := (square A).rationalHodgeClasses 1
  let T := abelianScalarExterior (K := K) C 2 b₀
  let w := T.symm.toLinearMap.comp (D.subtype.baseChange K)
  have hw (v : K ⊗[ℚ] D) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (hM : ∀ l, (M l).det = 1) :
      exteriorPower.map 2 (factorwiseAction b M) (w v) = w v := by
    obtain ⟨S, hS, hgroupS⟩ := hgroup M hM
    induction v using TensorProduct.inductionOn with
    | tmul a d =>
      have hd : (square A).IsRationalHodgeClass 1 d.val :=
        ((square A).mem_rationalHodgeClasses 1 _).1 d.property
      have h := exteriorTwo_fixes_hodge e A C b₀ (factorwiseAction b M) S hS hgroupS d.val hd
      change exteriorPower.map 2 (factorwiseAction b M) (T.symm (D.subtype.baseChange K (a ⊗ₜ[ℚ] d))) = _
      have he : w (a ⊗ₜ[ℚ] d) = a • T.symm ((1 : K) ⊗ₜ[ℚ] d.val) := by
        simp only [w, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
          Submodule.subtype_apply]
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change exteriorPower.map 2 (factorwiseAction b M) (w (a ⊗ₜ[ℚ] d)) = w (a ⊗ₜ[ℚ] d)
      rw [he, map_smul, h]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  obtain ⟨g, hg⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  have hinj : Function.Injective (D.subtype.baseChange K) := by
    apply Function.LeftInverse.injective (g := g.baseChange K)
    intro u
    have he : (g.baseChange K).comp (D.subtype.baseChange K) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
    exact LinearMap.congr_fun he u
  let f := (exteriorTwoSignature b).comp w
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    have hz := exteriorTwoSignature_eq_zero_of_fixed b (w v) (hw v) hv
    apply hinj
    rw [map_zero]
    apply T.symm.injective
    exact hz.trans (map_zero T.symm).symm
  rw [← Module.finrank_baseChange (R := K) (S := ℚ) (M' := D)]
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- The rational subspace generated by cup products of degree-two Hodge classes on the square. -/
def squareDivisorProducts (A : AbelianVariety) : Submodule ℚ ((square A).rationalCohomology 4) :=
  Submodule.span ℚ {c | ∃ x y, (square A).IsRationalHodgeClass 1 x ∧ (square A).IsRationalHodgeClass 1 y ∧
    evenCup (square A) 1 1 x y = c}

omit [FiniteDimensional ℚ K] in
/-- Testing the cup products of the three degree-two generators proves the
full projected divisor-product comparison used by the exceptional cycles. -/
theorem projected_squareDivisorProducts_of_generators (A : AbelianVariety)
    (s : Set ((square A).rationalCohomology 2)) (target : Submodule K (K ⊗[ℚ] (square A).rationalCohomology 4))
    (hs : ∀ x, (square A).IsRationalHodgeClass 1 x → x ∈ Submodule.span ℚ s)
    (hgenerators : ∀ x ∈ s, ∀ y ∈ s, (nativeSquareProjector22 A).baseChange K
      ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 x y) ∈ target)
    (c : (square A).rationalCohomology 4) (hc : c ∈ squareDivisorProducts A) :
    (nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] c) ∈ target := by
  let N := (square A).rationalCohomology 4
  let project : N →ₗ[ℚ] K ⊗[ℚ] N :=
    ((nativeSquareProjector22 A).baseChange K).restrictScalars ℚ ∘ₗ TensorProduct.mk ℚ K N 1
  let cup := (evenCup (square A) 1 1).compr₂ project
  let targetQ := target.restrictScalars ℚ
  have hcup (x y) (hx : x ∈ Submodule.span ℚ s) (hy : y ∈ Submodule.span ℚ s) : cup x y ∈ targetQ := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy => exact hgenerators x hx y hy
      | zero => rw [map_zero]; exact targetQ.zero_mem
      | add y z _ _ hy hz => rw [map_add]; exact targetQ.add_mem hy hz
      | smul a y _ hy => rw [map_smul]; exact targetQ.smul_mem a hy
    | zero => rw [map_zero, LinearMap.zero_apply]; exact targetQ.zero_mem
    | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply]; exact targetQ.add_mem hx hz
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply]; exact targetQ.smul_mem a hx
  have hle : squareDivisorProducts A ≤ targetQ.comap project := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact hcup x y (hs x hx) (hs y hy)
  exact hle hc

#print axioms square_hodgeTwo_mem_span_polarizations
#print axioms square_hodgeTwo_finrank_le_three

omit [FiniteDimensional ℚ K] in
/-- The split action on one factor supplies the three-dimensional bound
on the actual square by the functorial diagonal Hodge action. -/
theorem square_hodgeTwo_finrank_le_three_of_factorAction (e : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {idx : Type*} [Fintype idx] [LinearOrder idx] [LinearOrder (Fin 2 × idx)]
    (H : HodgeOne A) (J : HodgeOne (abelianProduct A A))
    (C : CupComparison (abelianProduct A A) J)
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianProduct A A).h1Holomorphic)
    (j₂ : J.antiholomorphic = (abelianProduct A A).h1Antiholomorphic)
    (b₀ : Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, extendCoefficients e _ (Mumford.ExteriorSquare.factorAction b M x) =
          S (extendCoefficients e _ x)) ∧ S ∈ rationalAlgebraicHodgeGroup H b₀) :
    Module.finrank ℚ ((square A).rationalHodgeClasses 1) ≤ 3 := by
  refine square_hodgeTwo_finrank_le_three e A C (powerRationalH1Basis A 1 b₀) (powerH1Basis A 1 b) ?_
  intro M hM
  obtain ⟨S, hS, hg⟩ := hgroup M hM
  exact ⟨Mumford.AbelianPowerHodge.powerDiagonal A 1 S,
    Mumford.AbelianPowerHodge.powerDiagonal_extend_intertwining e A 1 b M S hS,
    Mumford.AbelianPowerHodge.powerDiagonal_mem_hodge_group A 1 H J h₁ h₂ j₁ j₂ b₀ S hg⟩

#print axioms square_hodgeTwo_finrank_le_three_of_factorAction
#print axioms projected_squareDivisorProducts_of_generators

end

end Mumford.MumfordSquare
