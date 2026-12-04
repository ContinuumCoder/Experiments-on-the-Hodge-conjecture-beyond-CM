import Mumford.CubicLogWedgeFrame
import Mumford.CubicToricLogVolume

/-! Monomial coordinate changes act on native logarithmic Kähler
differentials by the same ray matrix as the chart computation. -/

namespace Mumford.Cubic

open KaehlerDifferential

noncomputable section
set_option maxHeartbeats 4200000

section Units

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

def unitLogDifferential (u : Aˣ) : Ω[A⁄K] :=
  u⁻¹.val • D K A u.val

theorem unitLogDifferential_mul (u v : Aˣ) :
    unitLogDifferential (K := K) (u*v) = unitLogDifferential u + unitLogDifferential v := by
  unfold unitLogDifferential
  rw [mul_inv_rev,Units.val_mul,Units.val_mul,Derivation.leibniz,smul_add,smul_smul,smul_smul]
  rw [mul_assoc,Units.inv_mul,mul_one,
    mul_comm v⁻¹.val u⁻¹.val,mul_assoc,Units.inv_mul,mul_one]
  exact add_comm _ _

def unitLogDifferentialMonoidHom : Aˣ →* Multiplicative Ω[A⁄K] where
  toFun u := Multiplicative.ofAdd (unitLogDifferential u)
  map_one' := by simp [unitLogDifferential]
  map_mul' u v := unitLogDifferential_mul u v

theorem unitLogDifferential_prod_pow {ι : Type*} (E : Finset ι) (u : ι → Aˣ) (n : ι → ℕ) :
    unitLogDifferential (K := K) (∏ i ∈ E, u i ^ n i) =
      ∑ i ∈ E, n i • unitLogDifferential (u i) := by
  let d := unitLogDifferentialMonoidHom (K := K) (A := A)
  change Multiplicative.toAdd (d (∏ i ∈ E, u i ^ n i)) = _
  rw [map_prod]
  simp [d,unitLogDifferentialMonoidHom]
  rfl

end Units

namespace Toric

abbrev NewtonChartTorus (a : Fin 29) :=
  Localization.Away (etalePolynomialBoundaryProduct (K := ℂ) (A := MvPolynomial (Fin 5) ℂ)
    (Finset.univ : Finset (Fin 5)))

def torusCoordinateUnit (a : Fin 29) (i : Fin 5) : (NewtonChartTorus a)ˣ :=
  (etalePolynomialBoundary_isUnit (K := ℂ) (A := MvPolynomial (Fin 5) ℂ)
    Finset.univ (Finset.mem_univ i)).unit

def monomialCoordinateUnit (a : Fin 29) (k : Fin 5) : (NewtonChartTorus a)ˣ :=
  ∏ i, torusCoordinateUnit a i ^ ray ((chart a).point i) k

theorem monomialCoordinateUnit_coe (a : Fin 29) (k : Fin 5) :
    (monomialCoordinateUnit a k).val =
      algebraMap (MvPolynomial (Fin 5) ℂ) (NewtonChartTorus a) (monomialCoordinate a k) := by
  unfold monomialCoordinateUnit
  change Units.coeHom _ (∏ i, torusCoordinateUnit a i ^ ray ((chart a).point i) k) = _
  rw [map_prod]
  let F := algebraMap (MvPolynomial (Fin 5) ℂ) (NewtonChartTorus a)
  have hP : (∏ i, (MvPolynomial.X i : MvPolynomial (Fin 5) ℂ) ^ ray ((chart a).point i) k) =
      monomialCoordinate a k := by
    rw [MvPolynomial.prod_X_pow,monomialCoordinate]
    apply congrArg (fun d : Fin 5 →₀ ℕ => MvPolynomial.monomial d (1 : ℂ))
    ext i
    simp [Finsupp.indicator_apply]
  calc
    _ = ∏ i, F (MvPolynomial.X i) ^ ray ((chart a).point i) k := by
      apply Finset.prod_congr rfl
      intro i _
      rw [map_pow]
      congr 1
    _ = F _ := by rw [← hP,map_prod]; simp only [map_pow]

theorem native_monomialLogDifferential (a : Fin 29) (k : Fin 5) :
    unitLogDifferential (K := ℂ) (monomialCoordinateUnit a k) =
      ∑ i, ray ((chart a).point i) k • unitLogDifferential (K := ℂ) (torusCoordinateUnit a i) :=
  unitLogDifferential_prod_pow Finset.univ (torusCoordinateUnit a) (fun i => ray ((chart a).point i) k)

def torusLogKaehlerBasis (a : Fin 29) :
    Module.Basis (Fin 5) (NewtonChartTorus a) Ω[NewtonChartTorus a⁄ℂ] :=
  (etalePolynomialKaehlerBasis (K := ℂ) (A := NewtonChartTorus a)).unitsSMul
    (fun i => (torusCoordinateUnit a i)⁻¹)

theorem torusLogKaehlerBasis_apply (a : Fin 29) (i : Fin 5) :
    torusLogKaehlerBasis a i = unitLogDifferential (K := ℂ) (torusCoordinateUnit a i) := by
  rw [torusLogKaehlerBasis,Module.Basis.unitsSMul_apply,etalePolynomialKaehlerBasis_apply]
  change _ = (torusCoordinateUnit a i)⁻¹.val • D ℂ (NewtonChartTorus a) (torusCoordinateUnit a i).val
  rw [torusCoordinateUnit,IsUnit.unit_spec]
  rfl

theorem native_monomialLogDifferential_coord (a : Fin 29) (i k : Fin 5) :
    (torusLogKaehlerBasis a).coord i (unitLogDifferential (K := ℂ) (monomialCoordinateUnit a k)) =
      (ray ((chart a).point i) k : NewtonChartTorus a) := by
  rw [native_monomialLogDifferential]
  simp only [← torusLogKaehlerBasis_apply,map_sum,map_nsmul,Module.Basis.coord_apply]
  simp [Module.Basis.repr_self,Finsupp.single_apply,Finset.sum_ite_eq',nsmul_eq_mul]

theorem native_logarithmicMinor (a : Fin 29) (i k : Fin 5) :
    let v (j : Fin 5) := unitLogDifferential (K := ℂ) (monomialCoordinateUnit a j)
    ((torusLogKaehlerBasis a).exteriorPower 4).repr
        (exteriorPower.ιMulti (NewtonChartTorus a) 4 (fun j => v (k.succAbove j))) (omittedFourIndex i) =
      (((complexChartMatrix a).map (algebraMap ℂ (NewtonChartTorus a))).submatrix i.succAbove k.succAbove).det := by
  have h := ordinaryFourWedge_transport_minor (torusLogKaehlerBasis a)
    (fun j => unitLogDifferential (K := ℂ) (monomialCoordinateUnit a j)) i k
  dsimp only at h ⊢
  refine h.trans ?_
  congr 1
  ext j l
  change (torusLogKaehlerBasis a).coord (i.succAbove j)
    (unitLogDifferential (K := ℂ) (monomialCoordinateUnit a (k.succAbove l))) =
    algebraMap ℂ (NewtonChartTorus a) (complexChartMatrix a (i.succAbove j) (k.succAbove l))
  rw [native_monomialLogDifferential_coord]
  change _ = algebraMap ℂ (NewtonChartTorus a)
    (((ray ((chart a).point (i.succAbove j)) (k.succAbove l) : ℕ) : ℤ) : ℂ)
  rw [Int.cast_natCast,map_natCast]

#print axioms monomialCoordinateUnit_coe
#print axioms native_monomialLogDifferential
#print axioms native_logarithmicMinor

end Toric
end
end Mumford.Cubic
