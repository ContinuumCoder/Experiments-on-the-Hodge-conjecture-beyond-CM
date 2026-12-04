import Mumford.CyclicEisensteinAffineNormalization
import Mathlib.RingTheory.AlgebraTower

/-! The actual finite Eisenstein chart by the two equations (w^2=Q) and (y^3=Pw). -/

namespace Mumford.CyclicEisensteinAffineNormalization

open Polynomial Algebra Module Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicIntegralCharacterComponents Mumford.CyclicEisensteinIntegralCoefficients

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

variable (p : IncidenceIndex → ℂ)

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev E := CurveField .eisenstein p

def secondaryPolynomial : R[X] := X^2 - C (lastBranchPolynomial p)

abbrev SecondaryRing := AdjoinRoot (secondaryPolynomial p)

def primaryPolynomial : (SecondaryRing p)[X] :=
  X^3 - C (algebraMap R (SecondaryRing p) (firstBranchPolynomial p) *
    AdjoinRoot.root (secondaryPolynomial p))

abbrev EisensteinAffineRing := AdjoinRoot (primaryPolynomial p)

abbrev chartY : EisensteinAffineRing p := AdjoinRoot.root (primaryPolynomial p)

abbrev chartW : EisensteinAffineRing p :=
  algebraMap (SecondaryRing p) (EisensteinAffineRing p) (AdjoinRoot.root (secondaryPolynomial p))

private theorem secondaryMonic : (secondaryPolynomial p).Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem primaryMonic : (primaryPolynomial p).Monic :=
  monic_X_pow_sub_C _ (by decide)

variable [Fact (Irreducible (coverPolynomial .eisenstein p))]

private def secondaryToField : SecondaryRing p →ₐ[R] E p :=
  AdjoinRoot.liftAlgHom (secondaryPolynomial p) (Algebra.ofId R (E p)) (secondaryCoordinate p) (by
    change eval₂ (algebraMap R (E p)) (secondaryCoordinate p) (secondaryPolynomial p) = 0
    rw [secondaryPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, secondaryCoordinate_sq]
    exact sub_self _)

private theorem secondaryToField_root :
    secondaryToField p (AdjoinRoot.root (secondaryPolynomial p)) = secondaryCoordinate p :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

def eisensteinAffineToField : EisensteinAffineRing p →ₐ[R] E p :=
  AdjoinRoot.liftAlgHom (primaryPolynomial p) (secondaryToField p) (coveringCoordinate .eisenstein p)
    (by
      change eval₂ (secondaryToField p).toRingHom (coveringCoordinate .eisenstein p)
        (primaryPolynomial p) = 0
      rw [primaryPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_mul]
      change coveringCoordinate .eisenstein p ^ 3 -
        secondaryToField p (algebraMap R (SecondaryRing p) (firstBranchPolynomial p)) *
          secondaryToField p (AdjoinRoot.root (secondaryPolynomial p)) = 0
      rw [(secondaryToField p).commutes, secondaryToField_root, coveringCoordinate_cubed]
      exact sub_self _)

theorem eisensteinAffineToField_y :
    eisensteinAffineToField p (chartY p) = coveringCoordinate .eisenstein p :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem eisensteinAffineToField_w :
    eisensteinAffineToField p (chartW p) = secondaryCoordinate p := by
  change AdjoinRoot.liftAlgHom (primaryPolynomial p) (secondaryToField p)
    (coveringCoordinate .eisenstein p) _ (AdjoinRoot.of _
      (AdjoinRoot.root (secondaryPolynomial p))) = _
  rw [AdjoinRoot.liftAlgHom_of, secondaryToField_root]

private def secondaryBasis : Basis (Fin 2) R (SecondaryRing p) :=
  (AdjoinRoot.powerBasis' (secondaryMonic p)).basis.reindex (finCongr (by apply natDegree_X_pow_sub_C))

private def primaryBasis : Basis (Fin 3) (SecondaryRing p) (EisensteinAffineRing p) := by
  letI : Nontrivial (SecondaryRing p) := (secondaryToField p).toRingHom.domain_nontrivial
  exact (AdjoinRoot.powerBasis' (primaryMonic p)).basis.reindex (finCongr (by apply natDegree_X_pow_sub_C))

/-- The rectangular basis consists of the six products (w^i y^j) with
(i<2) and (j<3). -/
def eisensteinAffineBasis : Basis (Fin 2 × Fin 3) R (EisensteinAffineRing p) :=
  (secondaryBasis p).smulTower (primaryBasis p)

private theorem eisensteinAffineBasis_apply (m : Fin 2 × Fin 3) :
    eisensteinAffineBasis p m = chartW p^(m.1 : ℕ) * chartY p^(m.2 : ℕ) := by
  rw [eisensteinAffineBasis, Basis.smulTower_apply, Algebra.smul_def]
  simp [secondaryBasis, primaryBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private def exponentIndex (m : Fin 2 × Fin 3) : Fin 6 :=
  ⟨3 * m.1.val + m.2.val, by have := m.1.isLt; have := m.2.isLt; omega⟩

private theorem exponentIndex_injective : Function.Injective exponentIndex := by
  intro m n h
  have hm₁ := m.1.isLt
  have hm₂ := m.2.isLt
  have hn₁ := n.1.isLt
  have hn₂ := n.2.isLt
  have h' : 3*m.1.val + m.2.val = 3*n.1.val + n.2.val := congrArg Fin.val h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem eisensteinAffineToField_injective : Function.Injective (eisensteinAffineToField p) := by
  let B := eisensteinAffineBasis p
  refine (eisensteinAffineToField p).toLinearMap.injective_of_linearIndependent B.span_eq ?_
  let a : Kˣ := Units.mk0 (algebraMap R K (firstBranchPolynomial p))
    (RatFunc.algebraMap_ne_zero (firstBranchPolynomial_ne_zero p))
  let u : Fin 2 × Fin 3 → Kˣ := fun m => a⁻¹ ^ m.1.val
  have he : (eisensteinAffineToField p).toLinearMap ∘ B =
      fun m => (u m : K) • characterBasis .eisenstein p (exponentIndex m) := by
    funext m
    change eisensteinAffineToField p (eisensteinAffineBasis p m) =
      (u m : K) • characterBasis .eisenstein p (exponentIndex m)
    rw [eisensteinAffineBasis_apply, map_mul, map_pow, map_pow,
      eisensteinAffineToField_w, eisensteinAffineToField_y, characterBasis_apply, Algebra.smul_def]
    change (secondaryCoordinate p)^m.1.val * (coveringCoordinate .eisenstein p)^m.2.val =
      algebraMap K (E p) (u m : K) * (coveringCoordinate .eisenstein p)^(3*m.1.val + m.2.val)
    rw [secondaryCoordinate, div_pow, pow_add, pow_mul]
    simp only [u, a, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, map_pow, map_inv₀,
      ← IsScalarTower.algebraMap_apply R K (E p)]
    rw [div_eq_mul_inv, inv_pow]
    let z := coveringCoordinate .eisenstein p
    let q := algebraMap R (E p) (firstBranchPolynomial p)
    change (z ^ 3)^m.1.val * (q^m.1.val)⁻¹ * z^m.2.val =
      (q^m.1.val)⁻¹ * ((z ^ 3)^m.1.val * z^m.2.val)
    rw [mul_left_comm, mul_assoc]
  rw [he]
  have hK₀ : LinearIndependent K
      (fun m => characterBasis .eisenstein p (exponentIndex m)) :=
    (characterBasis .eisenstein p).linearIndependent.comp exponentIndex exponentIndex_injective
  have hK : LinearIndependent K
      (fun m => (u m : K) • characterBasis .eisenstein p (exponentIndex m)) :=
    hK₀.units_smul u
  exact LinearIndependent.restrict_scalars (K := K)
    (fun _ _ h => IsFractionRing.injective R K (by simpa only [Algebra.smul_def, mul_one] using h)) hK

/-- The two equations give exactly the actual normal affine chart. -/
def eisensteinAffineIntegralClosureEquiv (hp : Function.Injective p) :
    EisensteinAffineRing p ≃ₐ[R] integralClosure R (E p) := by
  letI := AdjoinRoot.isIntegral_of_monic (secondaryMonic p)
  letI := AdjoinRoot.isIntegral_of_monic (primaryMonic p)
  let F := AlgHom.codRestrict (eisensteinAffineToField p) (integralClosure R (E p)) (fun a => by
    rw [mem_integralClosure_iff]
    exact (isIntegral_trans (R := R) a
      (Algebra.IsIntegral.isIntegral (R := SecondaryRing p) a)).map (eisensteinAffineToField p))
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro a c h
    exact eisensteinAffineToField_injective p (congrArg Subtype.val h)
  · intro ⟨a, ha⟩
    have hs : Algebra.adjoin R ({coveringCoordinate .eisenstein p, secondaryCoordinate p} : Set (E p)) ≤
        (eisensteinAffineToField p).range := by
      apply Algebra.adjoin_le
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨chartY p, eisensteinAffineToField_y p⟩
      · rcases Set.mem_singleton_iff.mp hz with rfl
        exact ⟨chartW p, eisensteinAffineToField_w p⟩
    have ha' : a ∈ integralClosure R (E p) := ha
    rw [eisensteinAffineIntegralClosure_eq_adjoin p hp] at ha'
    obtain ⟨c, hc⟩ := hs ha'
    exact ⟨c, Subtype.ext hc⟩

#print axioms eisensteinAffineIntegralClosureEquiv

theorem eisensteinAffineIntegralClosureEquiv_apply_val (hp : Function.Injective p)
    (u : EisensteinAffineRing p) :
    ((eisensteinAffineIntegralClosureEquiv p hp u : integralClosure R (E p)) : E p) =
      eisensteinAffineToField p u := rfl

end

end Mumford.CyclicEisensteinAffineNormalization
