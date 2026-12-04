import Mumford.CubicNativeLogDifferential
import Mumford.CubicNativePoleDifferential
import Mumford.CubicLogNormalCrossingResidue

/-! The logarithmic differential in a principal numerator lattice. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem nativeExteriorDerivative_natural_coefficient {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (q : ℕ) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    nativeExteriorDerivative B q (coefficientExteriorMap ℂ A B q w) =
      coefficientExteriorMap ℂ A B (q+1) (nativeExteriorDerivative A q w) := by
  let f (n : ℕ) := (coefficientExteriorMap ℂ A B n).restrictScalars ℂ
  change nativeExteriorDerivative B q (f q w) = f (q+1) (nativeExteriorDerivative A q w)
  induction w using nativeExterior_induction A q with
  | h0 => simp
  | ha w v hw hv => rw [map_add,map_add,map_add,map_add,hw,hv]
  | hs c w hw => rw [map_smul,map_smul,map_smul,map_smul,hw]
  | hg c v =>
    change nativeExteriorDerivative B q
        (coefficientExteriorMap ℂ A B q (c • exteriorPower.ιMulti A q (fun j => D ℂ A (v j)))) =
      coefficientExteriorMap ℂ A B (q+1)
        (nativeExteriorDerivative A q (c • exteriorPower.ιMulti A q (fun j => D ℂ A (v j))))
    rw [map_smul,← algebraMap_smul B,coefficientExteriorMap_mk,nativeExteriorDerivative_symbol,
      coefficientExteriorMap_mk]
    simp only [map_D]
    rw [nativeExteriorDerivative_symbol]
    congr 1
    funext j
    exact Fin.cases (by simp only [Fin.cons_zero,map_D]) (fun _ => by simp only [Fin.cons_succ,map_D]) j

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exterior_smul_injective (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) {t : A}
    (ht : IsRegular t) : Function.Injective fun w : ⋀[A]^q Ω[A⁄ℂ] => t • w := by
  intro x y h
  let c := b.exteriorPower q
  apply c.repr.injective
  ext j
  have h' := congrArg (fun w => c.repr w j) h
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul] at h'
  exact ht.left h'

theorem logNumeratorMap_squared (q : ℕ) (t : A) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    logNumeratorMap (q+1) t (logNumeratorMap q t w) = 0 := by
  apply Subtype.ext
  change ExteriorAlgebra.ι A (D ℂ A t) * (ExteriorAlgebra.ι A (D ℂ A t) * w.val) = 0
  rw [← mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]

private theorem exists_logNumeratorQuotient (q : ℕ) (t : A)
    (w : logNumeratorLattice (K := ℂ) q t) :
    ∃ η : ⋀[A]^(q+1) Ω[A⁄ℂ], logNumeratorMap q t w.val = t • η := by
  obtain ⟨η,hη⟩ := (mem_logNumeratorLattice q t w.val).mp w.property
  exact ⟨η,Subtype.ext hη⟩

def logNumeratorQuotient (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (t : A) (ht : IsRegular t) :
    logNumeratorLattice (K := ℂ) q t →ₗ[A] ⋀[A]^(q+1) Ω[A⁄ℂ] where
  toFun w := (exists_logNumeratorQuotient q t w).choose
  map_add' w v := by
    apply exterior_smul_injective b (q+1) ht
    change t • (exists_logNumeratorQuotient q t (w+v)).choose =
      t • ((exists_logNumeratorQuotient q t w).choose + (exists_logNumeratorQuotient q t v).choose)
    rw [← (exists_logNumeratorQuotient q t (w+v)).choose_spec,smul_add,
      ← (exists_logNumeratorQuotient q t w).choose_spec, ← (exists_logNumeratorQuotient q t v).choose_spec]
    exact map_add (logNumeratorMap q t) w.val v.val
  map_smul' a w := by
    apply exterior_smul_injective b (q+1) ht
    change t • (exists_logNumeratorQuotient q t (a • w)).choose =
      t • (a • (exists_logNumeratorQuotient q t w).choose)
    rw [← (exists_logNumeratorQuotient q t (a • w)).choose_spec,
      smul_comm t a, ← (exists_logNumeratorQuotient q t w).choose_spec]
    exact map_smul (logNumeratorMap q t) a w.val

theorem logNumeratorQuotient_spec (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (t : A)
    (ht : IsRegular t) (w : logNumeratorLattice (K := ℂ) q t) :
    t • logNumeratorQuotient b q t ht w = logNumeratorMap q t w.val :=
  (exists_logNumeratorQuotient q t w).choose_spec.symm

theorem nativeLogDifferential_mem (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (t : A)
    (ht : IsRegular t) (w : logNumeratorLattice (K := ℂ) q t) :
    nativeExteriorDerivative A q w.val - logNumeratorQuotient b q t ht w ∈
      logNumeratorLattice (K := ℂ) (q+1) t := by
  let η := logNumeratorQuotient b q t ht w
  have hη : t • η = logNumeratorMap q t w.val := logNumeratorQuotient_spec b q t ht w
  have hW : logNumeratorMap (q+1) t η = 0 := by
    apply exterior_smul_injective b (q+2) ht
    change t • logNumeratorMap (q+1) t η = t • 0
    rw [← map_smul, hη,logNumeratorMap_squared,smul_zero]
  have hD := congrArg (nativeExteriorDerivative A (q+1)) hη
  rw [nativeExteriorDerivative_smul, nativeExteriorDerivative_logNumeratorMap,hW,zero_add] at hD
  apply (mem_logNumeratorLattice (q+1) t _).mpr
  refine ⟨-nativeExteriorDerivative A (q+1) η,?_⟩
  have h : logNumeratorMap (q+1) t (nativeExteriorDerivative A q w.val - η) =
      t • (-nativeExteriorDerivative A (q+1) η) := by
    rw [map_sub,hW,sub_zero,smul_neg,hD,neg_neg]
  exact congrArg Subtype.val h

def nativeLogDifferential (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (t : A) (ht : IsRegular t) :
    logNumeratorLattice (K := ℂ) q t →ₗ[ℂ] logNumeratorLattice (K := ℂ) (q+1) t :=
  ((nativeExteriorDerivative A q).comp ((logNumeratorLattice (K := ℂ) q t).subtype.restrictScalars ℂ) -
    (logNumeratorQuotient b q t ht).restrictScalars ℂ).codRestrict
      (Submodule.restrictScalars ℂ (logNumeratorLattice (K := ℂ) (q+1) t))
      (nativeLogDifferential_mem b q t ht)

theorem nativeLogDifferential_square (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (t : A) (ht : IsRegular t)
    (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogDifferential b (q+1) t ht (nativeLogDifferential b q t ht w) = 0 := by
  let dw := nativeLogDifferential b q t ht w
  let η := logNumeratorQuotient b q t ht w
  have hη : t • η = logNumeratorMap q t w.val := logNumeratorQuotient_spec b q t ht w
  have hW : logNumeratorMap (q+1) t η = 0 := by
    apply exterior_smul_injective b (q+2) ht
    change t • logNumeratorMap (q+1) t η = t • 0
    rw [← map_smul,hη,logNumeratorMap_squared,smul_zero]
  have hD := congrArg (nativeExteriorDerivative A (q+1)) hη
  rw [nativeExteriorDerivative_smul,nativeExteriorDerivative_logNumeratorMap,hW,zero_add] at hD
  have hQ : logNumeratorQuotient b (q+1) t ht dw = -nativeExteriorDerivative A (q+1) η := by
    apply exterior_smul_injective b (q+2) ht
    change t • logNumeratorQuotient b (q+1) t ht dw = t • (-nativeExteriorDerivative A (q+1) η)
    rw [logNumeratorQuotient_spec, smul_neg,hD,neg_neg]
    change logNumeratorMap (q+1) t (nativeExteriorDerivative A q w.val - η) = _
    rw [map_sub,hW,sub_zero]
  apply Subtype.ext
  change nativeExteriorDerivative A (q+1) (nativeExteriorDerivative A q w.val - η) -
    logNumeratorQuotient b (q+1) t ht dw = 0
  rw [hQ,map_sub,nativeExteriorDerivative_square,zero_sub,sub_self]

theorem nativeLogDifferential_on_complement {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (t : A) (ht : IsRegular t)
    (u : Bˣ) (hu : (u : B) = algebraMap A B t) (w : logNumeratorLattice (K := ℂ) q t) :
    nativeExteriorDerivative B q ((u⁻¹).val • coefficientExteriorMap ℂ A B q w.val) =
      (u⁻¹).val • coefficientExteriorMap ℂ A B (q+1) (nativeLogDifferential b q t ht w).val := by
  let α := coefficientExteriorMap ℂ A B q w.val
  let η := logNumeratorQuotient b q t ht w
  have hη := congrArg (coefficientExteriorMap ℂ A B (q+1)) (logNumeratorQuotient_spec b q t ht w)
  have hn := LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap
    (K := ℂ) (B := B) q t) w.val
  change coefficientExteriorMap ℂ A B (q+1) (logNumeratorMap q t w.val) =
    logNumeratorMap q (algebraMap A B t) α at hn
  rw [map_smul, ← algebraMap_smul B,hn,← hu] at hη
  have hD : logNumeratorMap q (u⁻¹).val α = -(u⁻¹).val ^ 2 • logNumeratorMap q u.val α := by
    apply Subtype.ext
    change ExteriorAlgebra.ι B (D ℂ B (u⁻¹).val) * α.val =
      (-(u⁻¹).val ^ 2 : B) • (ExteriorAlgebra.ι B (D ℂ B u.val) * α.val)
    rw [native_D_unit_inv,map_neg,map_smul,neg_mul,smul_mul_assoc,neg_smul]
  change nativeExteriorDerivative B q ((u⁻¹).val • α) =
    (u⁻¹).val • coefficientExteriorMap ℂ A B (q+1) (nativeExteriorDerivative A q w.val - η)
  rw [nativeExteriorDerivative_smul,hD,← hη,map_sub,smul_sub,← nativeExteriorDerivative_natural_coefficient]
  have hw : (-(u⁻¹).val ^ 2 : B) * u.val = -(u⁻¹).val := by
    rw [neg_mul,pow_two,mul_assoc,Units.inv_mul,mul_one]
  rw [smul_smul,hw,neg_smul,sub_eq_add_neg]
  exact add_comm _ _

#print axioms nativeExteriorDerivative_natural_coefficient
#print axioms nativeLogDifferential_mem
#print axioms nativeLogDifferential_square
#print axioms nativeLogDifferential_on_complement

end
end Mumford.Cubic
