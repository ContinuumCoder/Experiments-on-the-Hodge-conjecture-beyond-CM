import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The square-root base change used in the compact covering comparison.
For an invertible parameter and invertible two, adjoining its square root
is finite free of rank two and étale. -/

namespace Mumford.QuadraticCover

open Polynomial Algebra Module

noncomputable section

variable {R : Type*} [CommRing R]

def rootEquation (a : R) : R[X] := X ^ 2 - C a

abbrev RootAlgebra (a : R) := AdjoinRoot (rootEquation a)

abbrev rootCoordinate (a : R) : RootAlgebra a := AdjoinRoot.root (rootEquation a)

theorem rootCoordinate_sq (a : R) : rootCoordinate a ^ 2 = algebraMap R (RootAlgebra a) a := by
  have h : AdjoinRoot.mk (rootEquation a) (rootEquation a) = 0 := AdjoinRoot.mk_self
  rw [rootEquation,map_sub,map_pow,AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

/-- The adjoined coordinate is invertible whenever the radicand is. -/
def rootUnit (a : Rˣ) : (RootAlgebra (a : R))ˣ where
  val := rootCoordinate (a : R)
  inv := algebraMap R _ (↑a⁻¹ : R) * rootCoordinate (a : R)
  val_inv := by
    rw [mul_left_comm, ← pow_two, rootCoordinate_sq, ← map_mul, Units.inv_mul, map_one]
  inv_val := by
    rw [mul_assoc, ← pow_two, rootCoordinate_sq, ← map_mul, Units.inv_mul, map_one]

theorem rootUnit_sq (a : Rˣ) : (rootUnit a : RootAlgebra (a : R)) ^ 2 = algebraMap R _ (a : R) :=
  rootCoordinate_sq (a : R)

private def scaleRootHom (a b : R) (u : Rˣ) (h : a = (u : R)^2 * b) : RootAlgebra a →ₐ[R] RootAlgebra b :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (algebraMap R _ (u : R) * rootCoordinate b) (by
    change Polynomial.aeval (algebraMap R (RootAlgebra b) (u : R) * rootCoordinate b) (X^2-C a) = 0
    simp only [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    rw [mul_pow,rootCoordinate_sq,h,map_mul,map_pow,sub_self])

private theorem scaleRootHom_coordinate (a b : R) (u : Rˣ) (h : a = (u : R)^2 * b) :
    scaleRootHom a b u h (rootCoordinate a) = algebraMap R _ (u : R) * rootCoordinate b :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Changing a radicand by the square of a unit gives an algebra isomorphism
over the same base, including on loci where the radicand vanishes. -/
def scaleRootEquiv (a b : R) (u : Rˣ) (h : a = (u : R)^2 * b) : RootAlgebra a ≃ₐ[R] RootAlgebra b := by
  have hg : b = (↑u⁻¹ : R)^2 * a := by
    rw [h, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  let f := scaleRootHom a b u h
  let g := scaleRootHom b a u⁻¹ hg
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp only [f,g, AlgHom.comp_apply, scaleRootHom_coordinate, map_mul, AlgHom.commutes, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · apply AdjoinRoot.algHom_ext
    simp only [f,g, AlgHom.comp_apply, scaleRootHom_coordinate, map_mul, AlgHom.commutes, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem scaleRootEquiv_coordinate (a b : R) (u : Rˣ) (h : a = (u : R)^2 * b) :
    scaleRootEquiv a b u h (rootCoordinate a) = algebraMap R _ (u : R) * rootCoordinate b :=
  scaleRootHom_coordinate a b u h

private theorem rootEquation_monic (a : R) : (rootEquation a).Monic :=
  monic_X_pow_sub_C a (by decide : (2 : ℕ) ≠ 0)

/-- The two basis coordinates are the constant and the root terms. -/
def twoBasis [Nontrivial R] (a : R) : Basis (Fin 2) R (RootAlgebra a) := by
  have hdeg : (rootEquation a).natDegree = 2 := by apply natDegree_X_pow_sub_C
  exact (AdjoinRoot.powerBasisAux' (rootEquation_monic a)).reindex (finCongr hdeg)

instance rootAlgebra_finite [Nontrivial R] (a : R) : Module.Finite R (RootAlgebra a) :=
  Module.Finite.of_basis (twoBasis a)

private def rootEtalePair (a t : Rˣ) (ht : (t : R) = 2) : StandardEtalePair R where
  f := rootEquation (a : R)
  monic_f := rootEquation_monic (a : R)
  g := 1
  cond := by
    have htwo : (2 : R) * (↑t⁻¹ : R) = 1 := by rw [← ht, Units.mul_inv]
    have ha : (a : R) * (↑a⁻¹ : R) = 1 := Units.mul_inv a
    refine ⟨C ((↑t⁻¹ : R) * (↑a⁻¹ : R)) * X, -C (↑a⁻¹ : R), 0, ?_⟩
    have hd : derivative (rootEquation (a : R)) = 2 * X := by
      simp [rootEquation]
      ring
    rw [hd,rootEquation,pow_zero]
    calc
      _ = C ((2 : R) * (↑t⁻¹ : R)) * C (↑a⁻¹ : R) * X^2 -
            C (↑a⁻¹ : R) * X^2 + C ((a : R) * (↑a⁻¹ : R)) := by
        simp only [map_mul,map_ofNat]
        ring
      _ = 1 := by simp [htwo,ha]

private def rootEtalePair_equiv (a t : Rˣ) (ht : (t : R) = 2) :
    (rootEtalePair a t ht).Ring ≃ₐ[R] RootAlgebra (a : R) := by
  let P := rootEtalePair a t ht
  have h₁ : P.HasMap (rootCoordinate (a : R)) := by
    constructor
    · exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    · change IsUnit (aeval (rootCoordinate (a : R)) (1 : R[X]))
      rw [map_one]
      exact isUnit_one
  let u := P.lift (rootCoordinate (a : R)) h₁
  let v := AdjoinRoot.liftAlgHom (rootEquation (a : R)) (Algebra.ofId R P.Ring) P.X P.hasMap_X.1
  have hvr : v (rootCoordinate (a : R)) = P.X := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom u v ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change u (v (rootCoordinate (a : R))) = rootCoordinate (a : R)
    rw [hvr,show u P.X = _ from P.lift_X _ _]
  · apply P.hom_ext
    change v (u P.X) = P.X
    rw [show u P.X = _ from P.lift_X _ _,hvr]

theorem rootAlgebra_etale (a t : Rˣ) (ht : (t : R) = 2) : Algebra.Etale R (RootAlgebra (a : R)) :=
  Algebra.Etale.of_equiv (rootEtalePair_equiv a t ht)

abbrev ParameterRing := Localization.Away (X : ℂ[X])

def parameterUnit : ParameterRingˣ := (IsLocalization.Away.algebraMap_isUnit (S := ParameterRing) (X : ℂ[X])).unit

abbrev ParameterSquareRootRing := RootAlgebra (parameterUnit : ParameterRing)

/-- The coordinate-ring cover obtained by adjoining `√c` on the locus
`c ≠ 0` of the parameter line. -/
theorem parameterSquareRoot_finite_etale : Algebra.Etale ParameterRing ParameterSquareRootRing ∧
    Nonempty (Basis (Fin 2) ParameterRing ParameterSquareRootRing) := by
  let : IsDomain ParameterRing := IsLocalization.Away.isDomain (S := ParameterRing)
    (show (Polynomial.X : ℂ[X]) ≠ 0 from Polynomial.X_ne_zero)
  let t : ParameterRingˣ := Units.map (algebraMap ℂ ParameterRing).toMonoidHom
    (Units.mk0 (2 : ℂ) (by norm_num))
  exact ⟨rootAlgebra_etale parameterUnit t (by change (algebraMap ℂ ParameterRing) 2 = 2; exact map_ofNat _ 2),
    ⟨twoBasis _⟩⟩

#print axioms rootAlgebra_etale
#print axioms scaleRootEquiv_coordinate
#print axioms parameterSquareRoot_finite_etale

end

end Mumford.QuadraticCover
