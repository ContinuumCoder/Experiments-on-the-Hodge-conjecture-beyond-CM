import MumfordUpstream.CyclicPeriodDeckNumberField
import MumfordUpstream.CyclicPeriodPrimitiveBettiRank
import OAI.AlgebraicGeometry.ComplexMultiplication.Hodge.Retract
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! The rational cyclotomic projector in the actual first Betti group of
each compact covering curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField Module Polynomial
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.Hodge.Retract
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

/-- The rational sum of deck powers that projects to the primitive factor. -/
def primitiveDeckProjectorPolynomial : CoverType → ℚ[X]
  | .gaussian => C (1 / 2) * (1 - X ^ 2)
  | .eisenstein => C (1 / 6) * (2 + X - X ^ 2 - 2 * X ^ 3 - X ^ 4 + X ^ 5)

private theorem annihilates_primitiveDeckProjector (b : CoverType) :
    (X ^ b.coverDegree - 1 : ℚ[X]) ∣ primitiveDeckFactor b * primitiveDeckProjectorPolynomial b := by
  cases b
  · refine ⟨-C (1 / 2), ?_⟩
    change (X ^ 2 + 1) * (C (1 / 2) * (1 - X ^ 2)) = (X ^ 4 - 1) * -C (1 / 2)
    ring
  · refine ⟨C (1 / 6) * (X - 2), ?_⟩
    change (X ^ 2 - X + 1) * (C (1 / 6) * (2 + X - X ^ 2 - 2 * X ^ 3 - X ^ 4 + X ^ 5)) =
      (X ^ 6 - 1) * (C (1 / 6) * (X - 2))
    ring

private theorem primitiveDeckProjector_sub_one (b : CoverType) :
    primitiveDeckFactor b ∣ primitiveDeckProjectorPolynomial b - 1 := by
  cases b
  · refine ⟨-C (1 / 2), ?_⟩
    change C (1 / 2) * (1 - X ^ 2) - 1 = (X ^ 2 + 1) * -C (1 / 2)
    norm_num
    have h : C (1 / 2 : ℚ) + C (1 / 2 : ℚ) = (1 : ℚ[X]) := by rw [← map_add]; norm_num
    linear_combination h
  · refine ⟨C (1 / 6) * (X ^ 3 - 3 * X - 4), ?_⟩
    change C (1 / 6) * (2 + X - X ^ 2 - 2 * X ^ 3 - X ^ 4 + X ^ 5) - 1 =
      (X ^ 2 - X + 1) * (C (1 / 6) * (X ^ 3 - 3 * X - 4))
    have h : 6 * C (1 / 6 : ℚ) = (1 : ℚ[X]) := by
      rw [show (6 : ℚ[X]) = C (6 : ℚ) from (map_natCast C 6).symm, ← map_mul]; norm_num
    linear_combination h

theorem primitiveDeckProjector_fixes_ker {K V : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V] [Module ℚ V] [IsScalarTower ℚ K V]
    (b : CoverType) (T : End K V) (x : V)
    (hx : (aeval T (primitiveDeckFactor b)) x = 0) :
    (aeval T (primitiveDeckProjectorPolynomial b)) x = x := by
  obtain ⟨a,ha⟩ := primitiveDeckProjector_sub_one b
  let ev : ℚ[X] →ₐ[ℚ] End K V := aeval T
  have h : (aeval T (primitiveDeckProjectorPolynomial b)) - 1 =
      (aeval T a) * (aeval T (primitiveDeckFactor b)) := by
    change ev (primitiveDeckProjectorPolynomial b) - 1 = ev a * ev (primitiveDeckFactor b)
    calc
      _ = ev (primitiveDeckProjectorPolynomial b - 1) := by simp
      _ = ev (a * primitiveDeckFactor b) := by rw [ha, mul_comm (primitiveDeckFactor b)]
      _ = _ := map_mul ev _ _
  have he := congrArg (fun f : End K V => f x) h
  change (aeval T (primitiveDeckProjectorPolynomial b)) x - x =
    (aeval T a) ((aeval T (primitiveDeckFactor b)) x) at he
  rw [hx, map_zero] at he
  exact sub_eq_zero.mp he

private theorem primitiveDeckProjector_range {K V : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V] [Module ℚ V] [IsScalarTower ℚ K V]
    (b : CoverType) (T : End K V) (hT : T ^ b.coverDegree = 1) :
    (aeval T (primitiveDeckProjectorPolynomial b)).range = (aeval T (primitiveDeckFactor b)).ker := by
  obtain ⟨a,ha⟩ := annihilates_primitiveDeckProjector b
  have h : (aeval T (primitiveDeckFactor b)) * (aeval T (primitiveDeckProjectorPolynomial b)) = 0 := by
    rw [← map_mul, ha, map_mul]
    simp [hT]
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    change ((aeval T (primitiveDeckFactor b)) * (aeval T (primitiveDeckProjectorPolynomial b))) v = 0
    rw [h, LinearMap.zero_apply]
  · intro hx
    exact ⟨x, primitiveDeckProjector_fixes_ker b T x hx⟩

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := compactPeriodVariety b p hp
private abbrev H := (V b p hp).rationalCohomology 1
private abbrev S := (compactPeriodBettiH1Deck b p hp ζ hζ).hom.hom

local instance : Module ℚ (compactPeriodBettiH1 b p hp) := Module.compHom _ (algebraMap ℚ ℂ)
local instance : IsScalarTower ℚ ℂ (compactPeriodBettiH1 b p hp) := IsScalarTower.of_compHom ℚ ℂ _

/-- Actual rational deck pullback on `H¹` of the compact curve. -/
def compactPeriodRationalDeck : End ℚ (H b p hp) :=
  (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 (compactPeriodDeckOver b p hp ζ hζ).hom).hom

private def complexificationEnd : End ℚ (H b p hp) →ₐ[ℚ] End ℂ (compactPeriodBettiH1 b p hp) := by
  let e : (ℂ ⊗[ℚ] H b p hp) ≃ₗ[ℂ] compactPeriodBettiH1 b p hp := bettiComplexificationEquiv (V b p hp) 1
  exact (e.conjAlgEquiv ℚ).toAlgHom.comp (Module.End.baseChangeHom ℚ ℂ (H b p hp))

private theorem faithfullyFlatOfFree {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Nontrivial M] [Module.Free R M] : Module.FaithfullyFlat R M :=
  inferInstance

private theorem complexificationEnd_injective : Function.Injective (complexificationEnd b p hp) := by
  intro A B hAB
  apply LinearMap.ext
  intro x
  let : Module.Free ℚ ℂ := Module.Free.of_basis (Basis.ofVectorSpace ℚ ℂ)
  let : Module.FaithfullyFlat ℚ ℂ := faithfullyFlatOfFree
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℚ) (B := ℂ) (H b p hp)
  let e := bettiComplexificationEquiv (V b p hp) 1
  apply e.injective
  have h := congrArg (fun f : End ℂ (compactPeriodBettiH1 b p hp) => f (e ((1 : ℂ) ⊗ₜ[ℚ] x))) hAB
  change e ((A.baseChange ℂ) (e.symm (e (1 ⊗ₜ[ℚ] x)))) =
    e ((B.baseChange ℂ) (e.symm (e (1 ⊗ₜ[ℚ] x)))) at h
  change e ((1 : ℂ) ⊗ₜ[ℚ] A x) = e ((1 : ℂ) ⊗ₜ[ℚ] B x)
  simpa only [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul] using h

private theorem complexificationEnd_rationalDeck :
    complexificationEnd b p hp (compactPeriodRationalDeck b p hp ζ hζ) = S b p hp ζ hζ := by
  let e := bettiComplexificationEquiv (V b p hp) 1
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := e.surjective x
  change e ((compactPeriodRationalDeck b p hp ζ hζ).baseChange ℂ (e.symm (e u))) = S b p hp ζ hζ (e u)
  rw [e.symm_apply_apply]
  exact complexification_pullback (V := V b p hp) (W := V b p hp)
    (compactPeriodDeckOver b p hp ζ hζ).hom 1 u

private def moduleAutomorphismEnd (M : ModuleCat ℂ) : Aut M →* End ℂ M where
  toFun f := ((@Aut.toEnd _ _ M) f).asHom.hom
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem complexDeck_pow : (S b p hp ζ hζ) ^ b.coverDegree = 1 := by
  have h₀ : ζ ≠ 0 := by
    intro h
    simp [h, b.coverDegree_ne_zero] at hζ
  let r : rootsOfUnity b.coverDegree ℂ := ⟨Units.mk0 ζ h₀, (mem_rootsOfUnity' _ _).mpr hζ⟩
  let f := (moduleAutomorphismEnd (compactPeriodBettiH1 b p hp)).comp (compactPeriodBettiH1DeckAction b p hp)
  have hr : r ^ b.coverDegree = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact hζ
  change f r ^ b.coverDegree = 1
  rw [← map_pow, hr, map_one]

theorem compactPeriodRationalDeck_pow : (compactPeriodRationalDeck b p hp ζ hζ) ^ b.coverDegree = 1 := by
  apply complexificationEnd_injective b p hp
  rw [map_pow, map_one, complexificationEnd_rationalDeck, complexDeck_pow]

/-- The deck pullback preserves the actual weight-one Hodge decomposition. -/
theorem compactPeriodRationalDeck_isHodgeMap :
    IsHodgeMap (canonicalH1 (V b p hp)) (canonicalH1 (V b p hp))
      (compactPeriodRationalDeck b p hp ζ hζ) := by
  let X := V b p hp
  let e : Complexification (H b p hp) ≃ₗ[ℂ] compactPeriodBettiH1 b p hp :=
    bettiComplexificationEquiv X 1
  let U : Submodule ℂ (compactPeriodBettiH1 b p hp) := X.pureBettiSubspace 1 0
  let D := (compactPeriodDeckOver b p hp ζ hζ).hom
  let T := compactPeriodRationalDeck b p hp ζ hζ
  intro x hx
  change e x ∈ U at hx
  change e ((T.baseChange ℂ) x) ∈ U
  have he := congrArg (fun f : End ℂ (compactPeriodBettiH1 b p hp) => f (e x))
    (complexificationEnd_rationalDeck b p hp ζ hζ)
  change e ((T.baseChange ℂ) (e.symm (e x))) = S b p hp ζ hζ (e x) at he
  rw [e.symm_apply_apply] at he
  rw [he]
  exact OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.complexBettiPullback_mem_pureBettiSubspace
    (V := X) (W := X) D 1 0 hx

/-- The rational projector is an explicit polynomial in the genuine deck
pullback on the original rational first cohomology. -/
def compactPeriodRationalPrimitiveProjector : End ℚ (H b p hp) :=
  aeval (compactPeriodRationalDeck b p hp ζ hζ) (primitiveDeckProjectorPolynomial b)

private theorem complexificationEnd_primitiveProjector :
    complexificationEnd b p hp (compactPeriodRationalPrimitiveProjector b p hp ζ hζ) =
      aeval (S b p hp ζ hζ) (primitiveDeckProjectorPolynomial b) := by
  unfold compactPeriodRationalPrimitiveProjector
  rw [← Polynomial.aeval_algHom_apply, complexificationEnd_rationalDeck]

theorem compactPeriodRationalPrimitiveProjector_range :
    (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range =
      (aeval (compactPeriodRationalDeck b p hp ζ hζ) (primitiveDeckFactor b)).ker :=
  primitiveDeckProjector_range b _ (compactPeriodRationalDeck_pow b p hp ζ hζ)

theorem compactPeriodRationalPrimitiveProjector_idempotent :
    let P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
    P * P = P := by
  dsimp only
  apply LinearMap.ext
  intro x
  have h : (compactPeriodRationalPrimitiveProjector b p hp ζ hζ) x ∈
      (aeval (compactPeriodRationalDeck b p hp ζ hζ) (primitiveDeckFactor b)).ker :=
    (compactPeriodRationalPrimitiveProjector_range b p hp ζ hζ) ▸ ⟨x,rfl⟩
  exact primitiveDeckProjector_fixes_ker b (compactPeriodRationalDeck b p hp ζ hζ)
    ((compactPeriodRationalPrimitiveProjector b p hp ζ hζ) x) h

private theorem half_turn {n : ℕ} (hn : n ≠ 0) (ζ : ℂ) (h : IsPrimitiveRoot ζ (2 * n)) : ζ ^ n = -1 := by
  have hs : (ζ ^ n)^2 = 1 := by rw [← pow_mul, mul_comm n]; exact h.pow_eq_one
  have hb : ζ ^ n ≠ 1 := h.pow_ne_one_of_pos_of_lt hn (by omega)
  have hfactor : (ζ ^ n - 1) * (ζ ^ n + 1) = 0 := by linear_combination hs
  exact eq_neg_iff_add_eq_zero.mpr ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hb))

private theorem primitiveRoot_reciprocal_ne (h : IsPrimitiveRoot ζ b.coverDegree) : ζ ≠ ζ⁻¹ := by
  have h₀ := h.ne_zero b.coverDegree_ne_zero
  intro he
  have hh : ζ ^ 2 = 1 := calc
    _ = ζ⁻¹ * ζ := by rw [pow_two, ← he]
    _ = _ := inv_mul_cancel₀ h₀
  exact h.pow_ne_one_of_pos_of_lt (by decide) (by cases b <;> decide) hh

private theorem primitiveFactor_map (h : IsPrimitiveRoot ζ b.coverDegree) :
    (primitiveDeckFactor b).map (algebraMap ℚ ℂ) = (X - C ζ) * (X - C ζ⁻¹) := by
  have h₀ := h.ne_zero b.coverDegree_ne_zero
  have hP := inv_mul_cancel₀ h₀
  have hF : (X - C ζ) * (X - C ζ⁻¹) = (X ^ 2 - C (ζ⁻¹ + ζ) * X + C (ζ⁻¹ * ζ) : ℂ[X]) := by
    rw [map_add, map_mul]
    ring
  rw [hF, hP, map_one]
  cases b
  · have hs : ζ ^ 2 = -1 := half_turn (n := 2) (by decide) ζ h
    have hsum : ζ⁻¹ + ζ = 0 := by
      apply (mul_eq_zero.mp (show (ζ⁻¹ + ζ) * ζ = 0 by rw [add_mul, hP, ← pow_two, hs, add_neg_cancel])).resolve_right h₀
    simp [primitiveDeckFactor, hsum]
  · have hs : ζ ^ 3 = -1 := half_turn (n := 3) (by decide) ζ h
    have hh : ζ + 1 ≠ 0 := by
      intro he
      have hz := eq_neg_iff_add_eq_zero.mpr he
      apply h.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide)
      rw [hz]
      norm_num
    have hq : ζ ^ 2 - ζ + 1 = 0 := by
      have he : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination hs
      exact (mul_eq_zero.mp he).resolve_left hh
    have hsum : ζ⁻¹ + ζ = 1 := by
      have ht : (ζ⁻¹ + ζ - 1) * ζ = 0 := by
        rw [sub_mul, add_mul, hP, ← pow_two, one_mul]
        linear_combination hq
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right h₀)
    simp [primitiveDeckFactor, hsum]

private theorem ker_two_distinct_characters {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : End ℂ W) (u v : ℂ) (hne : u ≠ v) :
    ((T - u • 1) * (T - v • 1)).ker = (T - u • 1).ker ⊔ (T - v • 1).ker := by
  let A : End ℂ W := T - u • 1
  let B : End ℂ W := T - v • 1
  have hAB : A * B = B * A := by
    have h (r : ℂ) (f : End ℂ W) : Commute (r • 1) f := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commutes r f
    have ht : Commute A T := (Commute.refl T).sub_left (h u T)
    exact (ht.sub_right (h v A).symm).eq
  change (A * B).ker = A.ker ⊔ B.ker
  apply le_antisymm
  · intro x hx
    have hA : A ((u - v)⁻¹ • B x) = 0 := by
      rw [map_smul, ← End.mul_apply, show (A * B) x = 0 from hx, smul_zero]
    have hB : B (-((u - v)⁻¹) • A x) = 0 := by
      rw [map_smul, ← End.mul_apply, ← hAB, show (A * B) x = 0 from hx, smul_zero]
    refine Submodule.mem_sup.mpr ⟨_,hA,_,hB,?_⟩
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]
    have hh : B x - A x = (u - v) • x := by
      change (T x - v • x) - (T x - u • x) = _
      rw [sub_smul]
      abel
    rw [hh, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  · apply sup_le
    · intro x hx
      change (A * B) x = 0
      rw [hAB, End.mul_apply, show A x = 0 from hx, map_zero]
    · intro x hx
      change (A * B) x = 0
      rw [End.mul_apply, show B x = 0 from hx, map_zero]

/-- Under canonical scalar extension, the rational projector has image
the sum of the two actual primitive complex deck eigenspaces. -/
theorem compactPeriodRationalPrimitiveProjector_complex_range (h : IsPrimitiveRoot ζ b.coverDegree) :
    let e : (ℂ ⊗[ℚ] H b p hp) ≃ₗ[ℂ] compactPeriodBettiH1 b p hp := bettiComplexificationEquiv (V b p hp) 1
    ((e.conjAlgEquiv ℚ) ((compactPeriodRationalPrimitiveProjector b p hp ζ hζ).baseChange ℂ)).range =
      compactPeriodDeckEigenspace b p hp ζ hζ ζ ⊔ compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹ := by
  change (complexificationEnd b p hp (compactPeriodRationalPrimitiveProjector b p hp ζ hζ)).range = _
  rw [complexificationEnd_primitiveProjector, primitiveDeckProjector_range b _ (complexDeck_pow b p hp ζ hζ)]
  let T := S b p hp ζ hζ
  have hMap : (algebraMap ℂ (End ℂ (compactPeriodBettiH1 b p hp))).comp (algebraMap ℚ ℂ) =
      algebraMap ℚ (End ℂ (compactPeriodBettiH1 b p hp)) := by
    apply RingHom.ext
    intro x
    exact IsScalarTower.algebraMap_apply ℚ ℂ (End ℂ (compactPeriodBettiH1 b p hp)) x |>.symm
  rw [Polynomial.aeval_eq_aeval_map hMap, primitiveFactor_map b ζ h, map_mul]
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  exact ker_two_distinct_characters T ζ ζ⁻¹ (primitiveRoot_reciprocal_ne b ζ h)

private theorem aeval_preserves_submodule {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℚ W]
    [IsScalarTower ℚ ℂ W] (T : End ℂ W) (U : Submodule ℂ W) (hT : ∀ x ∈ U, T x ∈ U)
    (f : ℚ[X]) (x : W) (hx : x ∈ U) : (aeval T f) x ∈ U := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem hf hg
  | monomial j a =>
    have hPow (n : ℕ) : (T ^ n) x ∈ U := by
      induction n with
      | zero => simpa using hx
      | succ n ih => rw [pow_succ', End.mul_apply]; exact hT _ ih
    rw [Polynomial.aeval_monomial, End.mul_apply,
      IsScalarTower.algebraMap_apply ℚ ℂ (End ℂ W), Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, End.one_apply]
    exact U.smul_mem _ (hPow j)

/-- The rational cyclic projector preserves the canonical weight-one
Hodge decomposition of the actual compact curve. -/
theorem compactPeriodRationalPrimitiveProjector_isHodgeMap :
    IsHodgeMap (canonicalH1 (V b p hp)) (canonicalH1 (V b p hp))
      (compactPeriodRationalPrimitiveProjector b p hp ζ hζ) := by
  let X := V b p hp
  let e : Complexification (H b p hp) ≃ₗ[ℂ] compactPeriodBettiH1 b p hp := bettiComplexificationEquiv X 1
  let U : Submodule ℂ (compactPeriodBettiH1 b p hp) := X.pureBettiSubspace 1 0
  let D := (compactPeriodDeckOver b p hp ζ hζ).hom
  let T := S b p hp ζ hζ
  let E := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
  have hStable (x : compactPeriodBettiH1 b p hp) (hx : x ∈ U) : T x ∈ U :=
    OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.complexBettiPullback_mem_pureBettiSubspace
      (V := X) (W := X) D 1 0 hx
  intro x hx
  change e x ∈ U at hx
  change e ((E.baseChange ℂ) x) ∈ U
  have he := congrArg (fun f : End ℂ (compactPeriodBettiH1 b p hp) => f (e x))
    (complexificationEnd_primitiveProjector b p hp ζ hζ)
  change e ((E.baseChange ℂ) (e.symm (e x))) = (aeval T (primitiveDeckProjectorPolynomial b)) (e x) at he
  rw [e.symm_apply_apply] at he
  rw [he]
  exact aeval_preserves_submodule T U hStable _ _ hx

theorem compactPeriodRationalPrimitiveProjector_retract :
    let P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
    P.rangeRestrict.comp P.range.subtype = LinearMap.id := by
  let P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
  change P.rangeRestrict.comp P.range.subtype = LinearMap.id
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  obtain ⟨y,hy⟩ := x.property
  change P x.val = x.val
  rw [← hy]
  exact LinearMap.congr_fun (compactPeriodRationalPrimitiveProjector_idempotent b p hp ζ hζ) y

/-- The primitive rational Betti subspace carries the induced weight-one
Hodge structure via the actual projector and inclusion. -/
def compactPeriodPrimitiveHodgeStructure :
    WeightOneHodgeStructure (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range :=
  let P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
  hodgeRetract (canonicalH1 (V b p hp)) P.range P.rangeRestrict
    (compactPeriodRationalPrimitiveProjector_retract b p hp ζ hζ)
    (compactPeriodRationalPrimitiveProjector_isHodgeMap b p hp ζ hζ)

theorem compactPeriodPrimitiveHodgeInclusion :
    IsHodgeMap (compactPeriodPrimitiveHodgeStructure b p hp ζ hζ) (canonicalH1 (V b p hp))
      (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range.subtype :=
  hodgeRetract_inclusion _ _ _ (compactPeriodRationalPrimitiveProjector_retract b p hp ζ hζ)
    (compactPeriodRationalPrimitiveProjector_isHodgeMap b p hp ζ hζ)

theorem compactPeriodPrimitiveHodgeRetraction :
    IsHodgeMap (canonicalH1 (V b p hp)) (compactPeriodPrimitiveHodgeStructure b p hp ζ hζ)
      (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).rangeRestrict := by
  let P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
  intro x hx
  change ((P.range.subtype.baseChange ℂ).comp (P.rangeRestrict.baseChange ℂ)) x ∈
    (canonicalH1 (V b p hp)).holomorphic
  rw [← LinearMap.baseChange_comp]
  exact compactPeriodRationalPrimitiveProjector_isHodgeMap b p hp ζ hζ x hx

/-- The rank of the original rational primitive factor is the sum of the
two native complex character ranks. The equality uses the actual split
inclusion and scalar extension, so there is no change of primitive model. -/
theorem compactPeriodRationalPrimitiveProjector_finrank (h : IsPrimitiveRoot ζ b.coverDegree) :
    finrank ℚ (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range =
      finrank ℂ (compactPeriodDeckEigenspace b p hp ζ hζ ζ) +
      finrank ℂ (compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹) := by
  let X := V b p hp
  let e : (ℂ ⊗[ℚ] H b p hp) ≃ₗ[ℂ] compactPeriodBettiH1 b p hp := bettiComplexificationEquiv X 1
  let : FiniteDimensional ℚ (H b p hp) := rationalCohomology_finiteDimensional X 1
  let : FiniteDimensional ℂ (compactPeriodBettiH1 b p hp) := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
  let i := P.range.subtype.baseChange ℂ
  let r := P.rangeRestrict.baseChange ℂ
  have hri (x : ℂ ⊗[ℚ] P.range) : r (i x) = x :=
    baseChange_retract P.range P.rangeRestrict (compactPeriodRationalPrimitiveProjector_retract b p hp ζ hζ) x
  have hP : P.baseChange ℂ = i.comp r :=
    LinearMap.baseChange_comp P.rangeRestrict P.range.subtype
  let f := e.toLinearMap.comp i
  have hf : Function.Injective f := e.injective.comp (Function.LeftInverse.injective hri)
  let T := complexificationEnd b p hp P
  have hT (x : compactPeriodBettiH1 b p hp) : T x = e (i (r (e.symm x))) := by
    change e ((P.baseChange ℂ) (e.symm x)) = _
    rw [hP]
    rfl
  have hR : f.range = T.range := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨f u, ?_⟩
      rw [hT]
      change e (i (r (e.symm (e (i u))))) = e (i u)
      rw [e.symm_apply_apply, hri]
    · rintro ⟨u,rfl⟩
      exact ⟨r (e.symm u), (hT u).symm⟩
  let E₁ := compactPeriodDeckEigenspace b p hp ζ hζ ζ
  let E₂ := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹
  have hSum : T.range = E₁ ⊔ E₂ := compactPeriodRationalPrimitiveProjector_complex_range b p hp ζ hζ h
  have hd : Disjoint E₁ E₂ := by
    apply Submodule.disjoint_def.mpr
    intro x h₁ h₂
    have h₁' : S b p hp ζ hζ x = ζ • x := sub_eq_zero.mp h₁
    have h₂' : S b p hp ζ hζ x = ζ⁻¹ • x := sub_eq_zero.mp h₂
    have hz : (ζ - ζ⁻¹) • x = 0 := by rw [sub_smul, h₁'.symm.trans h₂', sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (primitiveRoot_reciprocal_ne b ζ h))
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq E₁ E₂
  rw [hd.eq_bot, finrank_bot, add_zero] at hDim
  calc
    _ = finrank ℂ (ℂ ⊗[ℚ] P.range) := (Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := P.range)).symm
    _ = finrank ℂ f.range := (LinearMap.finrank_range_of_inj hf).symm
    _ = _ := by rw [hR, hSum]; exact hDim

#print axioms compactPeriodRationalDeck_pow
#print axioms compactPeriodRationalPrimitiveProjector_range
#print axioms compactPeriodRationalPrimitiveProjector_idempotent
#print axioms compactPeriodRationalPrimitiveProjector_complex_range
#print axioms compactPeriodRationalPrimitiveProjector_isHodgeMap
#print axioms compactPeriodPrimitiveHodgeStructure
#print axioms compactPeriodPrimitiveHodgeInclusion
#print axioms compactPeriodPrimitiveHodgeRetraction
#print axioms compactPeriodRationalPrimitiveProjector_finrank

end

end MumfordUpstream.CyclicPeriodCompactCurve
