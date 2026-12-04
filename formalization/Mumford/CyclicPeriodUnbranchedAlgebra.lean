import Mumford.CyclicPeriodField
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Localization.Away.Basic

/-! The finite étale coordinate algebra of the actual period cover away from
the eight marked points. -/

namespace Mumford.CyclicPeriodField

open Polynomial Algebra Module Mumford.Cubic

noncomputable section

variable {R : Type*} [CommRing R]

private def binomial (d : ℕ) (a : R) : R[X] := X ^ d - C a

private def binomialEtalePair (d : ℕ) (hd : d ≠ 0) (a t : Rˣ) (ht : (t : R) = d) :
    StandardEtalePair R where
  f := binomial d (a : R)
  monic_f := monic_X_pow_sub_C _ hd
  g := 1
  cond := by
    have hdeg : d - 1 + 1 = d := by omega
    have ht' : (d : R) * (↑t⁻¹ : R) = 1 := by rw [← ht, Units.mul_inv]
    have ha : (a : R) * (↑a⁻¹ : R) = 1 := Units.mul_inv a
    refine ⟨C ((↑t⁻¹ : R) * (↑a⁻¹ : R)) * X, -C (↑a⁻¹ : R), 0, ?_⟩
    rw [binomial, derivative_sub, derivative_C, sub_zero, derivative_X_pow, pow_zero]
    have hpow : (X : R[X]) ^ (d - 1) * X = X ^ d := by rw [← pow_succ, hdeg]
    calc
      _ = C ((d : R) * (↑t⁻¹ : R)) * C (↑a⁻¹ : R) *
            (X ^ (d - 1) * X) - C (↑a⁻¹ : R) * X ^ d + C ((a : R) * (↑a⁻¹ : R)) := by
        simp only [map_mul]
        ring
      _ = 1 := by simp [ht', ha, hpow]

private def binomialEtaleEquiv (d : ℕ) (hd : d ≠ 0) (a t : Rˣ) (ht : (t : R) = d) :
    (binomialEtalePair d hd a t ht).Ring ≃ₐ[R] AdjoinRoot (binomial d (a : R)) := by
  let P := binomialEtalePair d hd a t ht
  let x := AdjoinRoot.root (binomial d (a : R))
  have hx : P.HasMap x := by
    constructor
    · exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    · change IsUnit (aeval x (1 : R[X]))
      rw [map_one]
      exact isUnit_one
  let u := P.lift x hx
  let v := AdjoinRoot.liftAlgHom (binomial d (a : R)) (Algebra.ofId R P.Ring) P.X P.hasMap_X.1
  have hv : v x = P.X := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hu : u P.X = x := P.lift_X _ _
  refine AlgEquiv.ofAlgHom u v ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change u (v x) = x
    rw [hv, hu]
  · apply P.hom_ext
    change v (u P.X) = P.X
    rw [hu, hv]

theorem coverBranchPolynomial_ne_zero (b : CoverType) (p : IncidenceIndex → ℂ) :
    coverBranchPolynomial b p ≠ 0 := by
  unfold coverBranchPolynomial firstBranchPolynomial lastBranchPolynomial
  exact mul_ne_zero
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (p (.inl i)))))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (p (.inr i))))

/-- Localizing at the branch polynomial removes all eight marked points. -/
abbrev UnbranchedBaseRing (b : CoverType) (p : IncidenceIndex → ℂ) :=
  Localization.Away (coverBranchPolynomial b p)

def unbranchedRadicand (b : CoverType) (p : IncidenceIndex → ℂ) : (UnbranchedBaseRing b p)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := UnbranchedBaseRing b p)
    (coverBranchPolynomial b p)).unit

def unbranchedEquation (b : CoverType) (p : IncidenceIndex → ℂ) : (UnbranchedBaseRing b p)[X] :=
  binomial b.coverDegree (unbranchedRadicand b p : UnbranchedBaseRing b p)

abbrev UnbranchedCoverRing (b : CoverType) (p : IncidenceIndex → ℂ) :=
  AdjoinRoot (unbranchedEquation b p)

private lemma coverDegree_isUnit (b : CoverType) (p : IncidenceIndex → ℂ) :
    IsUnit (b.coverDegree : UnbranchedBaseRing b p) := by
  have hdegree : (b.coverDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  let t : (UnbranchedBaseRing b p)ˣ := Units.map (algebraMap ℂ (UnbranchedBaseRing b p)).toMonoidHom
    (Units.mk0 (b.coverDegree : ℂ) hdegree)
  have ht : (t : UnbranchedBaseRing b p) = b.coverDegree := by
    change algebraMap ℂ (UnbranchedBaseRing b p) (b.coverDegree : ℂ) =
      (b.coverDegree : UnbranchedBaseRing b p)
    cases b
    · change algebraMap ℂ (UnbranchedBaseRing .gaussian p) 4 = 4
      exact map_ofNat (algebraMap ℂ (UnbranchedBaseRing .gaussian p)) 4
    · change algebraMap ℂ (UnbranchedBaseRing .eisenstein p) 6 = 6
      exact map_ofNat (algebraMap ℂ (UnbranchedBaseRing .eisenstein p)) 6
  exact ⟨t, ht⟩

theorem unbranchedEquation_monic (b : CoverType) (p : IncidenceIndex → ℂ) :
    (unbranchedEquation b p).Monic :=
  monic_X_pow_sub_C _ b.coverDegree_ne_zero

/-- The monic equation has an invertible derivative in its unbranched quotient. -/
theorem unbranchedEquation_derivative_isUnit (b : CoverType) (p : IncidenceIndex → ℂ) :
    IsUnit (AdjoinRoot.mk (unbranchedEquation b p) (unbranchedEquation b p).derivative) := by
  obtain ⟨t, ht⟩ := coverDegree_isUnit b p
  let P := binomialEtalePair b.coverDegree b.coverDegree_ne_zero (unbranchedRadicand b p) t ht
  obtain ⟨f, g, j, h⟩ := P.cond
  have hp : (unbranchedEquation b p).derivative * f + unbranchedEquation b p * g = 1 := by
    change (unbranchedEquation b p).derivative * f + unbranchedEquation b p * g = 1^j at h
    simpa only [one_pow] using h
  have hq := congrArg (AdjoinRoot.mk (unbranchedEquation b p)) hp
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, map_one] at hq
  exact isUnit_iff_exists_inv.mpr ⟨_, hq⟩

/-- The Gaussian and Eisenstein affine cover algebras are finite free of
the full cover degree and are étale over the punctured line. -/
theorem unbranchedCover_finite_etale (b : CoverType) (p : IncidenceIndex → ℂ) :
    Algebra.Etale (UnbranchedBaseRing b p) (UnbranchedCoverRing b p) ∧
    Nonempty (Basis (Fin b.coverDegree) (UnbranchedBaseRing b p) (UnbranchedCoverRing b p)) := by
  let : IsDomain (UnbranchedBaseRing b p) :=
    IsLocalization.Away.isDomain (S := UnbranchedBaseRing b p) (coverBranchPolynomial_ne_zero b p)
  obtain ⟨t, ht⟩ := coverDegree_isUnit b p
  have hDeg : (unbranchedEquation b p).natDegree = b.coverDegree := by apply natDegree_X_pow_sub_C
  exact ⟨Algebra.Etale.of_equiv (binomialEtaleEquiv _ b.coverDegree_ne_zero _ t ht),
    ⟨(AdjoinRoot.powerBasisAux' (unbranchedEquation_monic b p)).reindex (finCongr hDeg)⟩⟩

#print axioms unbranchedCover_finite_etale
#print axioms unbranchedEquation_derivative_isUnit

end

end Mumford.CyclicPeriodField
