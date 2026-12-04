import HodgeComputer.Constructions.HoldoutCover.FiniteDifferentials
import Mumford.GaussianQuarticPencil

/-!
The general quartic in the Gaussian pencil has no projective Jacobian
zero over the geometric generic point. At a putative zero, applying the
extended parameter derivation forces both pencil products to vanish.
-/

namespace MumfordHodgeComputer.GaussianGenericQuartic

open Mumford.GaussianQuarticPencil HoldoutConstruction Polynomial
open scoped Differential

noncomputable section

variable {K L : Type*} [Field K] [CharZero K] [Field L]
  [Algebra (RatFunc K) L] [FiniteDimensional (RatFunc K) L]

local instance : Algebra ℤ (RatFunc K) := Ring.toIntAlgebra _

private def parameterDerivation : Derivation ℤ (RatFunc K) (RatFunc K) :=
  extendRingDerivation (L := RatFunc K) (timePolynomialDerivation (E := K))

omit [CharZero K] in
private theorem parameterDerivation_X : parameterDerivation (RatFunc.X : RatFunc K) = 1 := by
  change parameterDerivation (algebraMap K[X] (RatFunc K) X) = 1
  refine (extendRingDerivation_apply (L := RatFunc K) (timePolynomialDerivation (E := K)) X).trans ?_
  change algebraMap K[X] (RatFunc K) (derivative X) = 1
  rw [derivative_X,map_one]

omit [CharZero K] in
private theorem parameterDerivation_C (x : K) : parameterDerivation (RatFunc.C x) = 0 := by
  change parameterDerivation (algebraMap K[X] (RatFunc K) (C x)) = 0
  refine (extendRingDerivation_apply (L := RatFunc K) (timePolynomialDerivation (E := K)) (C x)).trans ?_
  change algebraMap K[X] (RatFunc K) (derivative (C x)) = 0
  rw [derivative_C,map_zero]

private abbrev coefficients (r : Fin 4 → K) : Fin 4 → L :=
  fun i => algebraMap (RatFunc K) L (RatFunc.C (r i))

private theorem directional_derivation_of_constants (D : Derivation ℤ L L)
    (r x : Fin 4 → L) (hr : ∀ i, D (r i) = 0) (hx : (∏ i, incidence (r i) x) ≠ 0) :
    D (∏ i, incidence (r i) x) = directional r x (fun j => D (x j)) := by
  classical
  let : Differential L := ⟨D⟩
  let f : Fin 4 → L := fun i => incidence (r i) x
  have hf (i : Fin 4) : f i ≠ 0 := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
  have hD (i : Fin 4) : D (f i) = incidence (r i) (fun j => D (x j)) := by
    unfold f incidence
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [D.leibniz,D.leibniz_pow,hr,smul_zero,smul_zero,smul_zero,add_zero,smul_eq_mul]
  have hL := Differential.logDeriv_prod (Fin 4) Finset.univ f (fun i _ => hf i)
  change D (∏ i, f i) / (∏ i, f i) = ∑ i, D (f i) / f i at hL
  rw [div_eq_iff hx] at hL
  rw [hL,Finset.sum_mul,directional]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hD, ← Finset.prod_erase_mul _ _ hi]
  field_simp [hf i]
  change (D (f i) * _) * f i = D (f i) * f i * _
  ring

private theorem pencilJacobian_nonzero_of_derivation
    (D : Derivation ℤ L L) (I J : Fin 4 → L) (h : Function.Injective (Sum.elim I J))
    (hcI : ∀ i, D (I i) = 0) (hcJ : ∀ i, D (J i) = 0)
    (α β : L) (hα : α ≠ 0) (hβ : β ≠ 0) (hdet : α * D β - β * D α ≠ 0)
    (x : Fin 4 → L) (hx : x ≠ 0)
    (he : α * (∏ i, incidence (I i) x) + β * (∏ i, incidence (J i) x) = 0) :
    ∃ w : Fin 4 → L, (C α * onLine I x w + C β * onLine J x w).coeff 1 ≠ 0 := by
  classical
  let P := ∏ i, incidence (I i) x
  let Q := ∏ i, incidence (J i) x
  change α * P + β * Q = 0 at he
  by_contra! hgrad
  have hP : P = 0 := by
    by_contra hP
    have hQ : Q ≠ 0 := by
      intro hQ
      exact mul_ne_zero hα hP (by simpa only [hQ,mul_zero,add_zero] using he)
    have hDP := directional_derivation_of_constants D I x hcI hP
    have hDQ := directional_derivation_of_constants D J x hcJ hQ
    have hd := hgrad (fun j => D (x j))
    rw [coeff_add,coeff_C_mul,coeff_C_mul,onLine_coeff_one,onLine_coeff_one,← hDP,← hDQ] at hd
    have hh := congrArg D he
    rw [map_add,D.leibniz,D.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_zero] at hh
    have hElim : P * D α + Q * D β = 0 := by linear_combination hh - hd
    have hDetP : (α * D β - β * D α) * P = 0 := by
      linear_combination D β * he - β * hElim
    exact mul_ne_zero hdet hP hDetP
  have hQ : Q = 0 := (mul_eq_zero.mp (by simpa only [hP,mul_zero,zero_add] using he)).resolve_left hβ
  obtain ⟨w,hw⟩ := quarticPencil_baseLocus_nonsingular I J h x hx α β hα hβ hP hQ
  exact hw (hgrad w)

private theorem extendParameter_constants (r : Fin 4 → K) (i : Fin 4) :
    extendFiniteDerivation (L := L) (parameterDerivation (K := K)) (coefficients r i) = 0 := by
  exact (extendFiniteDerivation_apply (L := L) parameterDerivation (RatFunc.C (r i))).trans
    ((congrArg (algebraMap (RatFunc K) L) (parameterDerivation_C (r i))).trans (map_zero _))

omit [CharZero K] [FiniteDimensional (RatFunc K) L] in
private theorem coefficients_injective (p q : Fin 4 → K) (h : Function.Injective (Sum.elim p q)) :
    Function.Injective (Sum.elim (coefficients (L := L) p) (coefficients (L := L) q)) := by
  have hinj := (algebraMap (RatFunc K) L).injective.comp ((RatFunc.C : K →+* RatFunc K).injective.comp h)
  have eq : Sum.elim (coefficients (L := L) p) (coefficients (L := L) q) =
      algebraMap (RatFunc K) L ∘ RatFunc.C ∘ Sum.elim p q := by
    funext s
    cases s <;> rfl
  rw [eq]
  exact hinj

private theorem extendParameter_X :
    extendFiniteDerivation (L := L) (parameterDerivation (K := K))
      (algebraMap (RatFunc K) L RatFunc.X) = 1 := by
  exact (extendFiniteDerivation_apply _ _).trans
    ((congrArg (algebraMap (RatFunc K) L) parameterDerivation_X).trans (map_one _))

/-- The branch quartic at the generic parameter has no nonzero zero with
all directional derivatives zero over any finite extension of the
parameter field. -/
theorem gaussianQuartic_genericJacobian_nonzero (p q : Fin 4 → K)
    (h : Function.Injective (Sum.elim p q))
    (x : Fin 4 → L) (hx : x ≠ 0)
    (hEq : algebraMap (RatFunc K) L RatFunc.X * (∏ i, incidence (coefficients p i) x) +
      (∏ i, incidence (coefficients q i) x) = 0) :
    ∃ w : Fin 4 → L,
      (C (algebraMap (RatFunc K) L RatFunc.X) * onLine (coefficients p) x w +
        onLine (coefficients q) x w).coeff 1 ≠ 0 := by
  classical
  let lam := algebraMap (RatFunc K) L RatFunc.X
  let I := coefficients (L := L) p
  let J := coefficients (L := L) q
  let D := extendFiniteDerivation (L := L) (parameterDerivation (K := K))
  have hlam : lam ≠ 0 := (map_ne_zero (algebraMap (RatFunc K) L)).mpr RatFunc.X_ne_zero
  have hD : D lam = 1 := extendParameter_X
  have hdet : lam * D 1 - 1 * D lam ≠ 0 := by simp [hD]
  obtain ⟨w,hw⟩ := pencilJacobian_nonzero_of_derivation D I J (coefficients_injective p q h)
    (extendParameter_constants p) (extendParameter_constants q) lam 1 hlam one_ne_zero hdet x hx
    (by simpa only [one_mul] using hEq)
  exact ⟨w,by simpa only [map_one,one_mul] using hw⟩

/-- The branch quartic in the original fixed-parameter equation is
`c²s P + (s-1) Q`. Its differential is nonzero at each projective
zero over a finite extension of the field of the parameter `s`. -/
theorem gaussianFixedFibreQuartic_genericJacobian_nonzero (p q : Fin 4 → K)
    (h : Function.Injective (Sum.elim p q)) (c : K) (hc : c ≠ 0)
    (x : Fin 4 → L) (hx : x ≠ 0)
    (s : L) (hs : s = algebraMap (RatFunc K) L RatFunc.X)
    (cL : L) (hcL : cL = algebraMap (RatFunc K) L (RatFunc.C c))
    (he : (cL^2*s) * (∏ i, incidence (coefficients p i) x) +
      (s-1) * (∏ i, incidence (coefficients q i) x) = 0) :
    ∃ w : Fin 4 → L,
      (C (cL^2*s) * onLine (coefficients p) x w + C (s-1) * onLine (coefficients q) x w).coeff 1 ≠ 0 := by
  let D := extendFiniteDerivation (L := L) (parameterDerivation (K := K))
  have hDs : D s = 1 := hs.symm ▸ extendParameter_X
  have hDc : D cL = 0 := hcL.symm ▸ extendParameter_constants (fun _ => c) (0 : Fin 4)
  have h₀ : cL ≠ 0 := hcL.symm ▸ (map_ne_zero (algebraMap (RatFunc K) L)).mpr
    ((map_ne_zero (RatFunc.C : K →+* RatFunc K)).mpr hc)
  have hα : cL^2*s ≠ 0 := mul_ne_zero (pow_ne_zero 2 h₀)
    (hs.symm ▸ (map_ne_zero (algebraMap (RatFunc K) L)).mpr RatFunc.X_ne_zero)
  have hβD : D (s-1) = 1 := by rw [map_sub,D.map_one_eq_zero,sub_zero,hDs]
  have hβ : s-1 ≠ 0 := by intro h; rw [h,map_zero] at hβD; exact zero_ne_one hβD
  have hαD : D (cL^2*s) = cL^2 := by rw [D.leibniz,D.leibniz_pow,hDc,hDs]; simp [smul_eq_mul]
  have hDet : (cL^2*s) * D (s-1) - (s-1) * D (cL^2*s) ≠ 0 := by
    rw [hβD,hαD,show cL^2*s*1-(s-1)*cL^2 = cL^2 by ring]
    exact pow_ne_zero 2 h₀
  exact pencilJacobian_nonzero_of_derivation D _ _ (coefficients_injective p q h)
    (extendParameter_constants p) (extendParameter_constants q) _ _ hα hβ hDet x hx he

omit [CharZero K] [FiniteDimensional (RatFunc K) L] in
private theorem squareLine_coeff_one (z w : L) : ((C z + C w * X)^2).coeff 1 = 2*z*w := by
  have hc : (derivative ((C z + C w * X)^2)).eval 0 = ((C z + C w * X)^2).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    norm_num
  have hD : derivative (C w * X) = C w := by
    rw [derivative_mul,derivative_C,derivative_X,zero_mul,mul_one,zero_add]
  rw [← hc,pow_two,derivative_mul]
  simp only [derivative_add,derivative_C,hD,zero_add,eval_add,eval_mul,eval_C,eval_X,
    mul_zero,add_zero]
  ring

/-- Each affine chart of the fixed-fibre double solid has no Jacobian
zero at the generic parameter. When the covering coordinate is nonzero
its derivative detects the point. At a branch point, subtracting a
radial vector puts a detecting direction in the affine chart. -/
theorem gaussianFixedFibreDoubleSolid_affineJacobian_nonzero (p q : Fin 4 → K)
    (h : Function.Injective (Sum.elim p q)) (c : K) (hc : c ≠ 0) (x : Fin 4 → L)
    (i : Fin 4) (hi : x i ≠ 0) (z : L)
    (s : L) (hs : s = algebraMap (RatFunc K) L RatFunc.X)
    (cL : L) (hcL : cL = algebraMap (RatFunc K) L (RatFunc.C c))
    (he : z^2 = (cL*s*(s-1)) * ((cL^2*s) * (∏ j, incidence (coefficients p j) x) +
      (s-1) * (∏ j, incidence (coefficients q j) x))) :
    ∃ (w : Fin 4 → L) (b : L), w i = 0 ∧
      (((C z + C b * X)^2) -
        C (cL*s*(s-1)) * (C (cL^2*s) * onLine (coefficients p) x w +
          C (s-1) * onLine (coefficients q) x w)).coeff 1 ≠ 0 := by
  let I := coefficients (L := L) p
  let J := coefficients (L := L) q
  let α := cL^2*s
  let β := s-1
  let γ := cL*s*(s-1)
  by_cases hz : z = 0
  · have hγ : γ ≠ 0 := by
      let D := extendFiniteDerivation (L := L) (parameterDerivation (K := K))
      have hDs : D s = 1 := hs.symm ▸ extendParameter_X
      have hβD : D (s-1) = 1 := by rw [map_sub,D.map_one_eq_zero,sub_zero,hDs]
      have hβ : s-1 ≠ 0 := by intro h; rw [h,map_zero] at hβD; exact zero_ne_one hβD
      have hs₀ : s ≠ 0 := by intro h; rw [h,map_zero] at hDs; exact zero_ne_one hDs
      have hc₀ : cL ≠ 0 := hcL.symm ▸ (map_ne_zero (algebraMap (RatFunc K) L)).mpr
        ((map_ne_zero (RatFunc.C : K →+* RatFunc K)).mpr hc)
      exact mul_ne_zero (mul_ne_zero hc₀ hs₀) hβ
    have hBranch : α * (∏ j, incidence (I j) x) + β * (∏ j, incidence (J j) x) = 0 := by
      change z^2 = γ * _ at he
      rw [hz,zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hγ
    have hx : x ≠ 0 := fun h => hi (congrFun h i)
    obtain ⟨w,hw⟩ := gaussianFixedFibreQuartic_genericJacobian_nonzero p q h c hc x hx s hs cL hcL hBranch
    let a := w i / x i
    let w' := w - a • x
    have hi' : w' i = 0 := by
      change w i - a * x i = 0
      rw [show a * x i = w i from div_mul_cancel₀ _ hi,sub_self]
    have hSame : α * directional I x w' + β * directional J x w' =
        α * directional I x w + β * directional J x w := by
      rw [directional_sub_radial,directional_sub_radial,directional_radial,directional_radial]
      linear_combination (-4*a) * hBranch
    refine ⟨w',0,hi',?_⟩
    rw [coeff_sub,squareLine_coeff_one,mul_zero,zero_sub,neg_ne_zero,coeff_C_mul,coeff_add,
      coeff_C_mul,coeff_C_mul,onLine_coeff_one,onLine_coeff_one,hSame]
    rw [coeff_add,coeff_C_mul,coeff_C_mul,onLine_coeff_one,onLine_coeff_one] at hw
    exact mul_ne_zero hγ hw
  · refine ⟨0,1,rfl,?_⟩
    let : CharZero L := charZero_of_injective_ringHom (algebraMap (RatFunc K) L).injective
    rw [coeff_sub,squareLine_coeff_one,mul_one,coeff_C_mul,coeff_add,coeff_C_mul,coeff_C_mul,
      onLine_coeff_one,onLine_coeff_one]
    simp [directional,incidence,hz]

#print axioms gaussianQuartic_genericJacobian_nonzero
#print axioms gaussianFixedFibreQuartic_genericJacobian_nonzero
#print axioms gaussianFixedFibreDoubleSolid_affineJacobian_nonzero

private theorem incidence_map {A B : Type*} [Field A] [Field B] (f : A →+* B) (t : A) (x : Fin 4 → A) :
    f (incidence t x) = incidence (f t) (f ∘ x) := by
  simp [incidence]

private theorem directional_map {A B : Type*} [Field A] [Field B] (f : A →+* B) (r x v : Fin 4 → A) :
    f (directional r x v) = directional (f ∘ r) (f ∘ x) (f ∘ v) := by
  simp [directional,incidence_map]

/-- The generic quartic has nonzero differential at every projective
geometric point. The coordinates of any candidate singularity generate
a finite extension to which the derivation proof applies. -/
theorem gaussianQuartic_geometricGenericJacobian_nonzero {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra (RatFunc K) Ω] [Algebra.IsAlgebraic (RatFunc K) Ω]
    (p q : Fin 4 → K) (h : Function.Injective (Sum.elim p q))
    (x : Fin 4 → Ω) (hx : x ≠ 0)
    (hEq : algebraMap (RatFunc K) Ω RatFunc.X * (∏ i, incidence (coefficients p i) x) +
      (∏ i, incidence (coefficients q i) x) = 0) :
    ∃ w : Fin 4 → Ω,
      (C (algebraMap (RatFunc K) Ω RatFunc.X) * onLine (coefficients p) x w +
        onLine (coefficients q) x w).coeff 1 ≠ 0 := by
  let A := IntermediateField.adjoin (RatFunc K) (Set.range x)
  let : Finite (Set.range x) := Set.finite_range x
  let : FiniteDimensional (RatFunc K) A :=
    IntermediateField.finiteDimensional_adjoin (fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
  let z (i : Fin 4) : A :=
    ⟨x i,IntermediateField.subset_adjoin (RatFunc K) (Set.range x) (Set.mem_range_self i)⟩
  let f : A →+* Ω := A.subtype
  have hfx : f ∘ z = x := rfl
  have hfParameter : f (algebraMap (RatFunc K) A RatFunc.X) = algebraMap (RatFunc K) Ω RatFunc.X := rfl
  have hfC (r : Fin 4 → K) : f ∘ coefficients (L := A) r = coefficients (L := Ω) r := rfl
  have hfCi (r : Fin 4 → K) (i : Fin 4) :
      f (coefficients (L := A) r i) = coefficients (L := Ω) r i := congrFun (hfC r) i
  have hz : z ≠ 0 := by
    intro h
    apply hx
    rw [← hfx,h]
    ext i
    exact map_zero f
  have hEz : algebraMap (RatFunc K) A RatFunc.X * (∏ i, incidence (coefficients p i) z) +
      (∏ i, incidence (coefficients q i) z) = 0 := by
    apply f.injective
    simpa only [map_add,map_mul,map_prod,map_zero,hfParameter,incidence_map,hfx,hfCi] using hEq
  obtain ⟨v,hv⟩ := gaussianQuartic_genericJacobian_nonzero p q h z hz hEz
  refine ⟨f ∘ v,?_⟩
  rw [coeff_add,coeff_C_mul,onLine_coeff_one,onLine_coeff_one] at hv ⊢
  have hfP := directional_map f (coefficients p) z v
  have hfQ := directional_map f (coefficients q) z v
  rw [hfx,hfC] at hfP hfQ
  rw [← hfP,← hfQ,← hfParameter,← map_mul,← map_add]
  exact (map_ne_zero f).mpr hv

#print axioms gaussianQuartic_geometricGenericJacobian_nonzero

end

end MumfordHodgeComputer.GaussianGenericQuartic
