import Mumford.CubicEtaleLogNumeratorLift
import Mumford.CubicLogNormalCrossingResidue
import Mumford.CubicNativeLogDifferential

/-! A simple pole along a Cartier ideal is an ideal-linear homomorphism
to regular forms. Its logarithmic condition is expressed independently
of any local equation by differentiating ideal elements modulo the ideal. -/

namespace Mumford.Cubic

open KaehlerDifferential TensorProduct
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

abbrev idealExterior (K : Type*) {A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (I : Ideal A) (q : ℕ) := ⋀[A ⧸ I]^q ((A ⧸ I) ⊗[A] Ω[A⁄K])

def reduceExterior (I : Ideal A) (q : ℕ) :
    (⋀[A]^q Ω[A⁄K]) →ₗ[A] idealExterior K I q :=
  BaseChange.map (TensorProduct.mk A (A ⧸ I) Ω[A⁄K] 1) q

private theorem reduceExterior_ideal_smul (I : Ideal A) (q : ℕ) (a : I)
    (w : ⋀[A]^q Ω[A⁄K]) : reduceExterior I q (a.val • w) = 0 := by
  have h : algebraMap A (A ⧸ I) a.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr a.property
  rw [map_smul, ← algebraMap_smul (A ⧸ I), h, zero_smul]

private theorem logNumeratorMap_add_equation (q : ℕ) (a b : A)
    (w : ⋀[A]^q Ω[A⁄K]) :
    logNumeratorMap q (a + b) w = logNumeratorMap q a w + logNumeratorMap q b w := by
  apply Subtype.ext
  change ExteriorAlgebra.ι A (D K A (a + b)) * w.val =
    ExteriorAlgebra.ι A (D K A a) * w.val + ExteriorAlgebra.ι A (D K A b) * w.val
  rw [map_add, map_add, add_mul]

/-- The reduction of minus the wedge with the derivative of an ideal
section is bilinear in the ideal section and the ambient form. -/
def idealLogPair (I : Ideal A) (q : ℕ) :
    I →ₗ[A] (⋀[A]^q Ω[A⁄K]) →ₗ[A] idealExterior K I (q + 1) where
  toFun a := -((reduceExterior I (q+1)).comp (logNumeratorMap q a.val))
  map_add' a b := by
    apply LinearMap.ext
    intro w
    change -reduceExterior I (q+1) (logNumeratorMap q (a.val + b.val) w) =
      -reduceExterior I (q+1) (logNumeratorMap q a.val w) +
        -reduceExterior I (q+1) (logNumeratorMap q b.val w)
    rw [logNumeratorMap_add_equation, map_add, neg_add]
  map_smul' r a := by
    apply LinearMap.ext
    intro w
    change -reduceExterior I (q+1) (logNumeratorMap q (r * a.val) w) =
      r • (-reduceExterior I (q+1) (logNumeratorMap q a.val w))
    rw [logNumeratorMap_mul, map_add, map_smul (reduceExterior I (q+1)),
      reduceExterior_ideal_smul I (q+1) a, add_zero, smul_neg]

/-- The obstruction evaluates the conormal differential on the two
ideal sections that clear the poles in the derivative. -/
def idealLogObstructionBilinear (I : Ideal A) (q : ℕ)
    (f : I →ₗ[A] ⋀[A]^q Ω[A⁄K]) :
    I →ₗ[A] I →ₗ[A] idealExterior K I (q+1) where
  toFun a := (idealLogPair I q a).comp f
  map_add' a b := by
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun (map_add (idealLogPair I q) a b) (f v)
  map_smul' r a := by
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun (map_smul (idealLogPair I q) r a) (f v)

def idealLogObstruction (I : Ideal A) (q : ℕ) :
    (I →ₗ[A] ⋀[A]^q Ω[A⁄K]) →ₗ[A] (I ⊗[A] I) →ₗ[A] idealExterior K I (q+1) where
  toFun f := TensorProduct.lift (idealLogObstructionBilinear I q f)
  map_add' f g := by
    apply TensorProduct.ext'
    intro a b
    change (idealLogPair I q a) (f b + g b) =
      (idealLogPair I q a) (f b) + (idealLogPair I q a) (g b)
    exact map_add _ _ _
  map_smul' r f := by
    apply TensorProduct.ext'
    intro a b
    change (idealLogPair I q a) (r • f b) = r • (idealLogPair I q a) (f b)
    exact map_smul _ _ _

@[simp]
theorem idealLogObstruction_tmul (I : Ideal A) (q : ℕ)
    (f : I →ₗ[A] ⋀[A]^q Ω[A⁄K]) (a b : I) :
    idealLogObstruction I q f (a ⊗ₜ[A] b) =
      -reduceExterior I (q+1) (logNumeratorMap q a.val (f b)) := by
  change TensorProduct.lift (idealLogObstructionBilinear I q f) (a ⊗ₜ[A] b) =
    idealLogObstructionBilinear I q f a b
  exact TensorProduct.lift.tmul a b

/-- Differentiating the equality obtained by clearing two ideal
sections proves that the conormal obstruction is symmetric. -/
theorem idealLogObstruction_tmul_swap {R : Type} [CommRing R] [Algebra ℂ R]
    (I : Ideal R) (q : ℕ) (f : I →ₗ[R] ⋀[R]^q Ω[R⁄ℂ]) (a b : I) :
    idealLogObstruction I q f (a ⊗ₜ[R] b) =
      idealLogObstruction I q f (b ⊗ₜ[R] a) := by
  have h : a.val • b = b.val • a := Subtype.ext (mul_comm a.val b.val)
  have h' : a.val • f b = b.val • f a := by
    rw [← map_smul, ← map_smul, h]
  have hd := congrArg (nativeExteriorDerivative R q) h'
  rw [nativeExteriorDerivative_smul, nativeExteriorDerivative_smul] at hd
  have hred := congrArg (reduceExterior (K := ℂ) I (q+1)) hd
  simp only [map_add, reduceExterior_ideal_smul I (q+1) a,
    reduceExterior_ideal_smul I (q+1) b, add_zero] at hred
  simpa only [idealLogObstruction_tmul] using congrArg Neg.neg hred

abbrev principalLogGenerator (t : A) : (Ideal.span ({t} : Set A) : Ideal A) :=
  ⟨t, Ideal.subset_span (Set.mem_singleton t)⟩

private theorem principalLogGenerator_spans (t : A) (a : (Ideal.span ({t} : Set A) : Ideal A)) :
    ∃ r : A, a = r • principalLogGenerator t := by
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp a.property
  exact ⟨r, Subtype.ext hr.symm⟩

/-- In a principal frame, the obstruction on all tensor arguments is
equivalent to the ordinary logarithmic numerator condition. -/
theorem idealLogObstruction_principal_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι A Ω[A⁄K]) (q : ℕ) (t : A)
    (f : (Ideal.span ({t} : Set A)) →ₗ[A] ⋀[A]^q Ω[A⁄K]) :
    idealLogObstruction (Ideal.span {t}) q f = 0 ↔
      f (principalLogGenerator t) ∈ logNumeratorLattice q t := by
  let g := principalLogGenerator t
  let δ := idealLogObstruction (Ideal.span {t}) q f
  have hg : δ (g ⊗ₜ[A] g) = 0 ↔ f g ∈ logNumeratorLattice q t := by
    rw [show δ (g ⊗ₜ[A] g) = -toHypersurfaceExterior (K := K) (q+1) t
        (logNumeratorMap q t (f g)) from idealLogObstruction_tmul _ _ _ _ _,
      neg_eq_zero, toHypersurfaceExterior_eq_zero_iff b]
    change (∃ w, logNumeratorMap q t (f g) = t • w) ↔
      (∃ w, t • w = logNumeratorMap q t (f g))
    exact exists_congr (fun _ => eq_comm)
  constructor
  · intro h
    apply hg.mp
    exact LinearMap.congr_fun h (g ⊗ₜ[A] g)
  · intro h
    change δ = 0
    apply TensorProduct.ext'
    intro a b'
    obtain ⟨r,hr⟩ := principalLogGenerator_spans t a
    obtain ⟨s,hs⟩ := principalLogGenerator_spans t b'
    change δ (a ⊗ₜ[A] b') = 0
    let B := idealLogObstructionBilinear (Ideal.span {t}) q f
    have hgg : B g g = 0 := (TensorProduct.lift.tmul g g).symm.trans (hg.mpr h)
    calc
      _ = B a b' := TensorProduct.lift.tmul a b'
      _ = r • (s • B g g) := by
        rw [hr, hs, map_smul B, LinearMap.smul_apply, map_smul]
      _ = 0 := by rw [hgg, smul_zero, smul_zero]

private def regularPrincipalGeneratorEquiv (t : A) (ht : IsRegular t) :
    A ≃ₗ[A] (Ideal.span ({t} : Set A) : Ideal A) := by
  let g := principalLogGenerator t
  let f : A →ₗ[A] (Ideal.span ({t} : Set A) : Ideal A) :=
    { toFun := fun a => a • g
      map_add' := fun a b => add_smul a b g
      map_smul' := fun a b => by
        change (a * b) • g = a • (b • g)
        exact mul_smul a b g }
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    exact ht.right (congrArg Subtype.val h)
  · intro a
    obtain ⟨r,hr⟩ := principalLogGenerator_spans t a
    exact ⟨r,hr.symm⟩

private def principalIdealHomNumerator (q : ℕ) (t : A) (ht : IsRegular t) :
    ((Ideal.span ({t} : Set A)) →ₗ[A] ⋀[A]^q Ω[A⁄K]) ≃ₗ[A] (⋀[A]^q Ω[A⁄K]) := by
  let I : Ideal A := Ideal.span {t}
  let g := principalLogGenerator t
  let G := regularPrincipalGeneratorEquiv t ht
  let e : (I →ₗ[A] ⋀[A]^q Ω[A⁄K]) →ₗ[A] (⋀[A]^q Ω[A⁄K]) :=
    { toFun := fun f => f g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective e ⟨?_,?_⟩
  · intro f h he
    apply LinearMap.ext
    intro a
    obtain ⟨r,hr⟩ := principalLogGenerator_spans t a
    change f g = h g at he
    rw [hr, map_smul, map_smul, he]
  · intro w
    refine ⟨(LinearMap.toSpanSingleton A _ w).comp G.symm.toLinearMap,?_⟩
    change G.symm g • w = w
    have h : G 1 = g := one_smul A g
    rw [← h, LinearEquiv.symm_apply_apply, one_smul]

/-- The equation-independent kernel on a regular principal chart
recovers the native logarithmic numerator module, by evaluation on
the chosen local generator. -/
def intrinsicLogKernelPrincipalEquiv {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι A Ω[A⁄K]) (q : ℕ) (t : A) (ht : IsRegular t) :
    LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {t}) q) ≃ₗ[A]
      logNumeratorLattice (K := K) q t := by
  let E := principalIdealHomNumerator (K := K) q t ht
  let f := E.toLinearMap.domRestrict (LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {t}) q))
  let L := logNumeratorLattice (K := K) q t
  refine LinearEquiv.ofBijective (f.codRestrict L (fun x => ?_)) ⟨?_,?_⟩
  · exact (idealLogObstruction_principal_iff b q t x.val).mp x.property
  · intro v w h
    have he : E v.val = E w.val := congrArg (fun v : L => v.val) h
    exact Subtype.ext (E.injective he)
  · intro v
    let w := E.symm v.val
    have hE : E w = v.val := E.apply_symm_apply v.val
    have hf : idealLogObstruction (K := K) (Ideal.span {t}) q w = 0 :=
      (idealLogObstruction_principal_iff b q t w).mpr (hE.symm ▸ v.property)
    exact ⟨⟨w,hf⟩, Subtype.ext hE⟩

@[simp]
theorem intrinsicLogKernelPrincipalEquiv_val {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι A Ω[A⁄K]) (q : ℕ) (t : A) (ht : IsRegular t)
    (f : LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {t}) q)) :
    (intrinsicLogKernelPrincipalEquiv (K := K) b q t ht f).val =
      f.val (principalLogGenerator t) := rfl

section Restriction

variable {B κ ι : Type*} [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Fintype κ] [LinearOrder κ] [Fintype ι] [LinearOrder ι]

def principalIdealCoefficientMap (t : A) :
    (Ideal.span ({t} : Set A) : Ideal A) →ₗ[A]
      (Ideal.span ({algebraMap A B t} : Set B) : Ideal B) where
  toFun a := ⟨algebraMap A B a.val, by
    obtain ⟨r,hr⟩ := principalLogGenerator_spans t a
    rw [hr]
    change algebraMap A B (r * t) ∈ Ideal.span {algebraMap A B t}
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))⟩
  map_add' a b := Subtype.ext (map_add (algebraMap A B) a.val b.val)
  map_smul' r a := Subtype.ext (by
    change algebraMap A B (r * a.val) = (r • algebraMap A B a.val : B)
    rw [Algebra.smul_def, map_mul])

/-- The intrinsic kernel restricts once the source and target ideals
have regular principal equations. This is the usual restriction of
the logarithmic numerator in these frames. -/
def intrinsicLogKernelPrincipalRestriction
    (bA : Module.Basis ι A Ω[A⁄K]) (bB : Module.Basis κ B Ω[B⁄K])
    (q : ℕ) (t : A) (ht : IsRegular t) (ht' : IsRegular (algebraMap A B t)) :
    LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {t}) q) →ₗ[A]
      LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {algebraMap A B t}) q) :=
  (LinearEquiv.restrictScalars A
    (intrinsicLogKernelPrincipalEquiv (K := K) bB q (algebraMap A B t) ht').symm).toLinearMap.comp
    ((logNumeratorRestriction (K := K) (B := B) q t).comp
      (intrinsicLogKernelPrincipalEquiv (K := K) bA q t ht).toLinearMap)

/-- The above restriction is intrinsic on all ideal sections. Its
value after extending an ideal section is the scalar extension of
the original regular form. This identity determines the map because
these ideal sections generate the extended ideal. -/
theorem intrinsicLogKernelPrincipalRestriction_apply
    (bA : Module.Basis ι A Ω[A⁄K]) (bB : Module.Basis κ B Ω[B⁄K])
    (q : ℕ) (t : A) (ht : IsRegular t) (ht' : IsRegular (algebraMap A B t))
    (f : LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {t}) q))
    (a : (Ideal.span ({t} : Set A) : Ideal A)) :
    (intrinsicLogKernelPrincipalRestriction bA bB q t ht ht' f).val
      (principalIdealCoefficientMap (B := B) t a) =
        coefficientExteriorMap K A B q (f.val a) := by
  let e := intrinsicLogKernelPrincipalEquiv (K := K) bB q (algebraMap A B t) ht'
  let r := intrinsicLogKernelPrincipalRestriction bA bB q t ht ht' f
  let w := logNumeratorRestriction (K := K) (B := B) q t
    (intrinsicLogKernelPrincipalEquiv (K := K) bA q t ht f)
  have he : e r = w := e.apply_symm_apply w
  have hn : r.val (principalLogGenerator (algebraMap A B t)) =
      coefficientExteriorMap K A B q (f.val (principalLogGenerator t)) := congrArg Subtype.val he
  obtain ⟨s,hs⟩ := principalLogGenerator_spans t a
  change r.val (principalIdealCoefficientMap (B := B) t a) = _
  rw [hs, map_smul (principalIdealCoefficientMap (B := B) t), map_smul f.val,
    map_smul (coefficientExteriorMap K A B q)]
  rw [← algebraMap_smul B s ((principalIdealCoefficientMap (B := B) t) (principalLogGenerator t))]
  change r.val ((algebraMap A B s) • principalLogGenerator (algebraMap A B t)) = _
  rw [map_smul r.val, hn, algebraMap_smul B]

theorem intrinsicLogKernelPrincipalRestriction_unique
    (bA : Module.Basis ι A Ω[A⁄K]) (bB : Module.Basis κ B Ω[B⁄K])
    (q : ℕ) (t : A) (ht : IsRegular t) (ht' : IsRegular (algebraMap A B t))
    (f : LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {t}) q))
    (g : LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {algebraMap A B t}) q))
    (hg : ∀ a : (Ideal.span ({t} : Set A) : Ideal A),
      g.val (principalIdealCoefficientMap (B := B) t a) =
        coefficientExteriorMap K A B q (f.val a)) :
    g = intrinsicLogKernelPrincipalRestriction bA bB q t ht ht' f := by
  let E := intrinsicLogKernelPrincipalEquiv (K := K) bB q (algebraMap A B t) ht'
  apply E.injective
  apply Subtype.ext
  change g.val (principalLogGenerator (algebraMap A B t)) =
    (intrinsicLogKernelPrincipalRestriction bA bB q t ht ht' f).val
      (principalLogGenerator (algebraMap A B t))
  exact (hg (principalLogGenerator t)).trans
    (intrinsicLogKernelPrincipalRestriction_apply bA bB q t ht ht' f
      (principalLogGenerator t)).symm

variable {C ν : Type*} [CommRing C] [Algebra K C] [Algebra A C] [Algebra B C]
  [IsScalarTower K B C] [IsScalarTower K A C] [IsScalarTower A B C]
  [Fintype ν] [LinearOrder ν]

/-- Two successive extensions agree with direct extension on every
image of an ideal section. Both evaluations take values in the same
module of regular forms even when the two displayed denominators
use different algebra maps. -/
theorem intrinsicLogKernelPrincipalRestriction_comp_apply
    (bA : Module.Basis ι A Ω[A⁄K]) (bB : Module.Basis κ B Ω[B⁄K])
    (bC : Module.Basis ν C Ω[C⁄K]) (q : ℕ) (t : A)
    (ht : IsRegular t) (htB : IsRegular (algebraMap A B t))
    (htC : IsRegular (algebraMap A C t))
    (htBC : IsRegular (algebraMap B C (algebraMap A B t)))
    (f : LinearMap.ker (idealLogObstruction (K := K) (Ideal.span {t}) q))
    (a : (Ideal.span ({t} : Set A) : Ideal A)) :
    (intrinsicLogKernelPrincipalRestriction bB bC q (algebraMap A B t) htB htBC
        (intrinsicLogKernelPrincipalRestriction bA bB q t ht htB f)).val
      (principalIdealCoefficientMap (B := C) (algebraMap A B t)
        (principalIdealCoefficientMap (B := B) t a)) =
    (intrinsicLogKernelPrincipalRestriction bA bC q t ht htC f).val
      (principalIdealCoefficientMap (B := C) t a) := by
  rw [intrinsicLogKernelPrincipalRestriction_apply bB bC,
    intrinsicLogKernelPrincipalRestriction_apply bA bB,
    intrinsicLogKernelPrincipalRestriction_apply bA bC,
    coefficientExteriorMap_comp_apply (K := K) (B := B)]

end Restriction

#print axioms idealLogObstruction_tmul
#print axioms idealLogObstruction_tmul_swap
#print axioms idealLogObstruction_principal_iff
#print axioms intrinsicLogKernelPrincipalEquiv
#print axioms intrinsicLogKernelPrincipalRestriction_apply
#print axioms intrinsicLogKernelPrincipalRestriction_comp_apply

end
end Mumford.Cubic
