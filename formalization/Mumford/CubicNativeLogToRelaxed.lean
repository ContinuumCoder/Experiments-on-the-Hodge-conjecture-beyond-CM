import Mumford.CubicNativeResidueDifferential
import Mumford.CubicLogDifferentialRestriction

/-! The strict logarithmic complex maps to the complex allowing a
simple strict pole in the first term and a double pole in the last. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [LinearOrder ι]

def strictLogToRelaxed (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A)
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g)) (s : ℕ) :
    logNumeratorLattice (K := ℂ) q (g*t) →ₗ[A] logNumeratorLattice (K := ℂ) q t :=
  ((LinearMap.lsmul A (⋀[A]^q Ω[A⁄ℂ]) (g^s)).comp
    (logNumeratorLattice (K := ℂ) q (g*t)).subtype).codRestrict (logNumeratorLattice (K := ℂ) q t)
      fun w => Submodule.smul_mem _ _ (mem_logNumeratorLattice_mul b q g t ht' hg' w.val w.property).2

private def relaxedNormalWedge (q : ℕ) (g t : A) :
    logNumeratorLattice (K := ℂ) q t →ₗ[A] logNumeratorLattice (K := ℂ) (q+1) t :=
  ((logNumeratorMap q g).comp (logNumeratorLattice (K := ℂ) q t).subtype).codRestrict _
    (fun w => logNumeratorMap_mem_crossing q t g w.val w.property)

def nativeRelaxedDifferential (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A) (ht : IsRegular t) :
    (logNumeratorLattice (K := ℂ) q t).restrictScalars ℂ →ₗ[ℂ]
      (logNumeratorLattice (K := ℂ) (q+1) t).restrictScalars ℂ :=
  let L := (logNumeratorLattice (K := ℂ) (q+1) t).restrictScalars ℂ
  let f := ((LinearMap.lsmul A (⋀[A]^(q+1) Ω[A⁄ℂ]) g).restrictScalars ℂ).comp
    (L.subtype.comp (nativeLogDifferential b q t ht))
  let e := ((logNumeratorMap q g).comp (logNumeratorLattice (K := ℂ) q t).subtype).restrictScalars ℂ
  (f-e).codRestrict L fun w =>
    Submodule.sub_mem (logNumeratorLattice (K := ℂ) (q+1) t)
      (Submodule.smul_mem _ g (nativeLogDifferential b q t ht w).property) (relaxedNormalWedge q g t w).property

theorem strictLogToRelaxed_differential (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A)
    (hg : IsRegular g) (ht : IsRegular t)
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (w : logNumeratorLattice (K := ℂ) q (g*t)) :
    nativeRelaxedDifferential b q g t ht (strictLogToRelaxed b q g t ht' hg' 0 w) =
      strictLogToRelaxed b (q+1) g t ht' hg' 1 (nativeLogDifferential b q (g*t) (hg.mul ht) w) := by
  have hw := mem_logNumeratorLattice_mul b q g t ht' hg' w.val w.property
  let wG : logNumeratorLattice (K := ℂ) q g := ⟨w.val,hw.1⟩
  let wT : logNumeratorLattice (K := ℂ) q t := ⟨w.val,hw.2⟩
  have hT : strictLogToRelaxed b q g t ht' hg' 0 w = wT := by
    apply Subtype.ext
    change (g^0) • w.val = w.val
    rw [pow_zero,one_smul]
  rw [hT]
  apply Subtype.ext
  change g • (nativeExteriorDerivative A q w.val - logNumeratorQuotient b q t ht wT) -
      logNumeratorMap q g w.val =
    (g^1) • (nativeExteriorDerivative A q w.val - logNumeratorQuotient b q (g*t) (hg.mul ht) w)
  rw [pow_one, logNumeratorQuotient_crossing b q g t hg ht hg' ht' w]
  change g • (nativeExteriorDerivative A q w.val - logNumeratorQuotient b q t ht wT) -
      logNumeratorMap q g w.val =
    g • (nativeExteriorDerivative A q w.val -
      (logNumeratorQuotient b q g hg wG + logNumeratorQuotient b q t ht wT))
  rw [← logNumeratorQuotient_spec b q g hg wG,smul_sub,smul_sub,smul_add]
  abel

theorem strictLogToRelaxed_changeEquations (b : Basis ι A Ω[A⁄ℂ]) (q s : ℕ)
    (g t : A) (u v : Aˣ)
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (hT : IsRegular (algebraMap A (hypersurfaceRing ((u : A)*g)) ((v : A)*t)))
    (hG : IsRegular (algebraMap A (hypersurfaceRing ((v : A)*t)) ((u : A)*g)))
    (w : logNumeratorLattice (K := ℂ) q (g*t)) :
    let w' := changeNumeratorEquation q (g*t) (u*v) w
    let he : (((u*v : Aˣ) : A)*(g*t)) = ((u : A)*g)*((v : A)*t) := by simp only [Units.val_mul]; ring
    let w'' : logNumeratorLattice (K := ℂ) q (((u : A)*g)*((v : A)*t)) :=
      ⟨w'.val,he ▸ w'.property⟩
    (strictLogToRelaxed b q ((u : A)*g) ((v : A)*t) hT hG s w'').val =
      (u : A)^(s+1) • (changeNumeratorEquation q t v (strictLogToRelaxed b q g t ht' hg' s w)).val := by
  dsimp only
  change (((u : A)*g)^s) • ((((u*v : Aˣ) : A)) • w.val) =
    (u : A)^(s+1) • ((v : A) • ((g^s) • w.val))
  rw [Units.val_mul,mul_pow,pow_succ,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem strictLogToRelaxed_normalized_changeEquations {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (b : Basis ι A Ω[A⁄ℂ]) (q s : ℕ)
    (g t : A) (u v : Aˣ) (tB : Bˣ)
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (hT : IsRegular (algebraMap A (hypersurfaceRing ((u : A)*g)) ((v : A)*t)))
    (hG : IsRegular (algebraMap A (hypersurfaceRing ((v : A)*t)) ((u : A)*g)))
    (w : logNumeratorLattice (K := ℂ) q (g*t)) :
    let vB := Units.map (algebraMap A B).toMonoidHom v
    let w' := changeNumeratorEquation q (g*t) (u*v) w
    let he : (((u*v : Aˣ) : A)*(g*t)) = ((u : A)*g)*((v : A)*t) := by simp only [Units.val_mul]; ring
    let w'' : logNumeratorLattice (K := ℂ) q (((u : A)*g)*((v : A)*t)) :=
      ⟨w'.val,he ▸ w'.property⟩
    ((vB * tB)⁻¹).val •
      coefficientExteriorMap ℂ A B q (strictLogToRelaxed b q ((u : A)*g) ((v : A)*t) hT hG s w'').val =
    (algebraMap A B (u : A))^(s+1) •
      (tB⁻¹.val • coefficientExteriorMap ℂ A B q (strictLogToRelaxed b q g t ht' hg' s w).val) := by
  dsimp only
  rw [strictLogToRelaxed_changeEquations b q s g t u v ht' hg' hT hG w]
  let vB := Units.map (algebraMap A B).toMonoidHom v
  let x := (strictLogToRelaxed b q g t ht' hg' s w).val
  change ((vB * tB)⁻¹).val • coefficientExteriorMap ℂ A B q ((u : A)^(s+1) • ((v : A) • x)) = _
  have hφ : coefficientExteriorMap ℂ A B q ((u : A)^(s+1) • ((v : A) • x)) =
      (algebraMap A B (u : A))^(s+1) • (vB.val • coefficientExteriorMap ℂ A B q x) := by
    rw [map_smul, ← algebraMap_smul B, map_pow,map_smul,← algebraMap_smul B]
    rfl
  rw [hφ]
  simp only [smul_smul]
  congr 1
  change (tB⁻¹.val * vB⁻¹.val) * ((algebraMap A B (u : A))^(s+1) * vB.val) =
    (algebraMap A B (u : A))^(s+1) * tB⁻¹.val
  calc
    _ = ((algebraMap A B (u : A))^(s+1) * tB⁻¹.val) * (vB⁻¹.val * vB.val) := by ring
    _ = _ := by rw [Units.inv_mul,mul_one]

theorem nativeRelaxedDifferential_on_complement {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A)
    (ht : IsRegular t) (u v : Bˣ) (hu : u.val = algebraMap A B t) (hv : v.val = algebraMap A B g)
    (w : logNumeratorLattice (K := ℂ) q t) :
    nativeExteriorDerivative B q (v⁻¹.val • (u⁻¹.val • coefficientExteriorMap ℂ A B q w.val)) =
      (v⁻¹.val ^ 2) • (u⁻¹.val •
        coefficientExteriorMap ℂ A B (q+1) (nativeRelaxedDifferential b q g t ht w).val) := by
  let ω := coefficientExteriorMap ℂ A B q w.val
  let η := coefficientExteriorMap ℂ A B (q+1) (nativeLogDifferential b q t ht w).val
  have hD := nativeLogDifferential_on_complement b q t ht u hu w
  have hNat := LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B) q g) w.val
  change coefficientExteriorMap ℂ A B (q+1) (logNumeratorMap q g w.val) =
    logNumeratorMap q (algebraMap A B g) ω at hNat
  have hE : logNumeratorMap q v⁻¹.val (u⁻¹.val • ω) =
    ((-(v⁻¹.val^2)) * u⁻¹.val) • logNumeratorMap q v.val ω := by
    apply Subtype.ext
    change ExteriorAlgebra.ι B (D ℂ B v⁻¹.val) * (u⁻¹.val • ω.val) =
      ((-(v⁻¹.val^2)) * u⁻¹.val) • (ExteriorAlgebra.ι B (D ℂ B v.val) * ω.val)
    rw [native_D_unit_inv,map_neg,map_smul,neg_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp only [neg_mul,neg_smul]
  have hImage : coefficientExteriorMap ℂ A B (q+1) (nativeRelaxedDifferential b q g t ht w).val =
      v.val • η - logNumeratorMap q v.val ω := by
    change coefficientExteriorMap ℂ A B (q+1)
      (g • (nativeLogDifferential b q t ht w).val - logNumeratorMap q g w.val) = _
    rw [map_sub,map_smul, ← algebraMap_smul B,hNat,← hv]
  rw [nativeExteriorDerivative_smul,hE,hD,hImage,smul_sub,smul_sub]
  have hvCancel : (v⁻¹.val^2) * (u⁻¹.val * v.val) = v⁻¹.val * u⁻¹.val := calc
    _ = (v⁻¹.val * u⁻¹.val) * (v⁻¹.val * v.val) := by ring
    _ = _ := by rw [Units.inv_mul,mul_one]
  simp only [neg_mul,smul_smul,hvCancel]
  rw [sub_eq_add_neg]
  have hNeg :
      (-(v⁻¹.val ^ 2 * u⁻¹.val) : B) • logNumeratorMap q v.val ω =
        -((v⁻¹.val ^ 2 * u⁻¹.val) • logNumeratorMap q v.val ω) :=
    neg_smul (v⁻¹.val ^ 2 * u⁻¹.val : B) (logNumeratorMap q v.val ω)
  rw [hNeg]
  exact add_comm (-((v⁻¹.val ^ 2 * u⁻¹.val) • logNumeratorMap q v.val ω))
    ((v⁻¹.val * u⁻¹.val) • η)

theorem nativeRelaxedNumerator_changeMonomial {B : Type} [CommRing B] [Algebra ℂ B]
    (q : ℕ) (m g : B) (w : ⋀[B]^q Ω[B⁄ℂ]) :
    (m*g) • nativeExteriorDerivative B q (m • w) - logNumeratorMap q (m*g) (m • w) =
      m^2 • (g • nativeExteriorDerivative B q w - logNumeratorMap q g w) := by
  rw [nativeExteriorDerivative_smul,logNumeratorMap_mul,
    map_smul (logNumeratorMap (K := ℂ) q m),map_smul (logNumeratorMap (K := ℂ) q g)]
  simp only [smul_add,smul_sub,smul_smul,pow_two]
  have h (x y : B) (v : ⋀[B]^(q+1) Ω[B⁄ℂ]) : ((x*y)*x) • v = ((x*x)*y) • v := by
    rw [mul_assoc x y x,mul_comm y x,← mul_assoc x x y]
  rw [h m g (nativeExteriorDerivative B q w),mul_comm g m]
  abel

theorem nativeRelaxedDifferential_commonNumerator {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A)
    (ht : IsRegular t) (u : Bˣ) (hu : u.val = algebraMap A B t) (m : B)
    (w : logNumeratorLattice (K := ℂ) q t) :
    let ω := u⁻¹.val • coefficientExteriorMap ℂ A B q w.val
    let F := m * algebraMap A B g
    F • nativeExteriorDerivative B q (m • ω) - logNumeratorMap q F (m • ω) =
      m^2 • (u⁻¹.val • coefficientExteriorMap ℂ A B (q+1) (nativeRelaxedDifferential b q g t ht w).val) := by
  intro ω F
  rw [nativeRelaxedNumerator_changeMonomial]
  congr 1
  have hNat := LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B) q g) w.val
  change coefficientExteriorMap ℂ A B (q+1) (logNumeratorMap q g w.val) =
    logNumeratorMap q (algebraMap A B g) (coefficientExteriorMap ℂ A B q w.val) at hNat
  change (algebraMap A B g) • nativeExteriorDerivative B q ω - logNumeratorMap q (algebraMap A B g) ω =
    u⁻¹.val • coefficientExteriorMap ℂ A B (q+1)
      (g • (nativeLogDifferential b q t ht w).val - logNumeratorMap q g w.val)
  have hImage : coefficientExteriorMap ℂ A B (q+1)
      (g • (nativeLogDifferential b q t ht w).val - logNumeratorMap q g w.val) =
    (algebraMap A B g) • coefficientExteriorMap ℂ A B (q+1) (nativeLogDifferential b q t ht w).val -
      logNumeratorMap q (algebraMap A B g) (coefficientExteriorMap ℂ A B q w.val) := by
    rw [map_sub,map_smul,← algebraMap_smul B,hNat]
  rw [hImage,smul_sub]
  have hω : nativeExteriorDerivative B q ω =
      u⁻¹.val • coefficientExteriorMap ℂ A B (q+1) (nativeLogDifferential b q t ht w).val :=
    nativeLogDifferential_on_complement b q t ht u hu w
  rw [hω]
  change (algebraMap A B g) • (u⁻¹.val • coefficientExteriorMap ℂ A B (q+1) (nativeLogDifferential b q t ht w).val) -
      logNumeratorMap q (algebraMap A B g) (u⁻¹.val • coefficientExteriorMap ℂ A B q w.val) = _
  rw [map_smul (logNumeratorMap (K := ℂ) q (algebraMap A B g)),smul_comm (algebraMap A B g) u⁻¹.val]

#print axioms strictLogToRelaxed_differential
#print axioms strictLogToRelaxed_changeEquations
#print axioms strictLogToRelaxed_normalized_changeEquations
#print axioms nativeRelaxedDifferential_on_complement
#print axioms nativeRelaxedDifferential_commonNumerator

end
end Mumford.Cubic
