import MumfordUpstream.AffineTangentDualNumber

/-! A native tangent vector is tangent to a smooth affine quotient
exactly when it annihilates the quotient ideal. -/

namespace MumfordUpstream.AffineTangentDualNumber

open TrivSqZeroExt
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open Set Function
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def derivationOfDualPoint (x : affineComplexPoints A) (F : A →ₐ[ℂ] DualNumber ℂ)
    (hF : ∀ a, (F a).fst = x a) :
    letI := x.toRingHom.toAlgebra
    Derivation ℂ A ℂ := by
  let _ := x.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq fun a => (x.commutes a).symm
  refine
    { toFun := fun a => (F a).snd
      map_add' := ?_
      map_smul' := ?_
      map_one_eq_zero' := ?_
      leibniz' := ?_ }
  · intro a b
    change (F (a+b)).snd = _
    rw [map_add,snd_add]
  · intro c a
    change (F (c • a)).snd = _
    rw [Algebra.smul_def, map_mul, F.commutes, snd_mul]
    rw [show algebraMap ℂ (DualNumber ℂ) c = inl c from rfl]
    simp [smul_eq_mul,op_smul_eq_mul]
  · change (F 1).snd = 0
    rw [map_one,snd_one]
  · intro a b
    change (F (a*b)).snd = a • (F b).snd + b • (F a).snd
    rw [map_mul,snd_mul,hF,hF]
    change x a • (F b).snd + MulOpposite.op (x b) • (F a).snd =
      x a * (F b).snd + x b * (F a).snd
    simp [smul_eq_mul,op_smul_eq_mul,mul_comm]

private abbrev E (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] :=
  Fin (genericDifferentialRank ℂ A) → ℂ

variable [IsDomain A] [Algebra.Smooth ℂ A] [IsDomain B] [Algebra.Smooth ℂ B]

def nativeAffineDifferential (f : A →ₐ[ℂ] B) (x : affineComplexPoints B) : E B →L[ℂ] E A :=
  mfderiv 𝓘(ℂ, E B) 𝓘(ℂ, E A) (affineComplexPoints.comap f) x

theorem nativeAffineTangentDerivation_comp (f : A →ₐ[ℂ] B) (x : affineComplexPoints B) (v : E B) (a : A) :
    nativeAffineTangentDerivation (x.comp f) (nativeAffineDifferential f x v) a =
      nativeAffineTangentDerivation x v (f a) := by
  rw [nativeAffineTangentDerivation_apply, nativeAffineTangentDerivation_apply]
  have hd := mfderiv_comp x
    ((SmoothAffineMaps.contMDiff_smoothDomain_eval a ω).mdifferentiableAt (by decide))
    ((SmoothAffineMaps.contMDiff_smoothDomain_comap f ω).mdifferentiableAt (by decide))
  exact (congrArg (fun d : E B →L[ℂ] ℂ => d v) hd).symm

omit [IsDomain B] [Algebra.Smooth ℂ B] in
/-- A native tangent direction lies in the image of the smooth
closed subscheme exactly when its point derivation kills the ideal. -/
theorem nativeAffineTangent_quotient_lifts_iff (I : Ideal A) [IsDomain (A ⧸ I)]
    [Algebra.Smooth ℂ (A ⧸ I)] (y : affineComplexPoints (A ⧸ I))
    (v : E A) :
    (∃ w : E (A ⧸ I), nativeAffineDifferential (Ideal.Quotient.mkₐ ℂ I) y w = v) ↔
      ∀ a ∈ I, nativeAffineTangentDerivation (y.comp (Ideal.Quotient.mkₐ ℂ I)) v a = 0 := by
  let B := A ⧸ I
  let f : A →ₐ[ℂ] B := Ideal.Quotient.mkₐ ℂ I
  let x := y.comp f
  let _ := x.toRingHom.toAlgebra
  let δ := nativeAffineTangentDerivation x v
  constructor
  · rintro ⟨w,rfl⟩ a ha
    rw [nativeAffineTangentDerivation_comp f y]
    rw [show f a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro hδ
    have hI : I ≤ RingHom.ker (dualPoint x δ).toRingHom := by
      intro a ha
      apply (dualPoint_mem_ker x δ a).mpr
      refine ⟨?_,hδ a ha⟩
      change y (f a) = 0
      rw [show f a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    let Y := Ideal.Quotient.liftₐ I (dualPoint x δ) hI
    have hY (b : B) : (Y b).fst = y b := by
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
      rfl
    let _ := y.toRingHom.toAlgebra
    let ε := derivationOfDualPoint y Y hY
    obtain ⟨w, hw⟩ := nativeAffineTangentDerivation_surjective y ε
    refine ⟨w, nativeAffineTangentDerivation_injective x ?_⟩
    apply Derivation.ext
    intro a
    rw [nativeAffineTangentDerivation_comp f y, hw]
    rfl

omit [IsDomain B] [Algebra.Smooth ℂ B] in
/-- For a smooth scheme-theoretic intersection, the tangent
conditions of the separate ideals hold simultaneously. -/
theorem nativeAffineTangent_intersection_lifts_iff {ι : Type*} (I : ι → Ideal A)
    [IsDomain (A ⧸ (⨆ i, I i))] [Algebra.Smooth ℂ (A ⧸ (⨆ i, I i))]
    (y : affineComplexPoints (A ⧸ (⨆ i, I i))) (v : E A) :
    (∃ w : E (A ⧸ (⨆ i, I i)),
      nativeAffineDifferential (Ideal.Quotient.mkₐ ℂ (⨆ i, I i)) y w = v) ↔
      ∀ i a, a ∈ I i → nativeAffineTangentDerivation (y.comp (Ideal.Quotient.mkₐ ℂ (⨆ i, I i))) v a = 0 := by
  rw [nativeAffineTangent_quotient_lifts_iff]
  let x := y.comp (Ideal.Quotient.mkₐ ℂ (⨆ i, I i))
  let δ := nativeAffineTangentDerivation x v
  constructor
  · exact fun h i a ha => h a (le_iSup I i ha)
  · intro h
    have hI : (⨆ i, I i) ≤ RingHom.ker (dualPoint x δ).toRingHom := by
      apply iSup_le
      intro i a ha
      apply (dualPoint_mem_ker x δ a).mpr
      refine ⟨?_,h i a ha⟩
      change y (Ideal.Quotient.mk (⨆ i, I i) a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le_iSup I i ha), map_zero]
    intro a ha
    exact ((dualPoint_mem_ker x δ a).mp (hI ha)).2

#print axioms nativeAffineTangentDerivation_comp
#print axioms nativeAffineTangent_quotient_lifts_iff
#print axioms nativeAffineTangent_intersection_lifts_iff

end
end MumfordUpstream.AffineTangentDualNumber
