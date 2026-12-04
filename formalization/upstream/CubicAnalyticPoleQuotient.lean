import MumfordUpstream.CubicMeromorphicGerms
import Mumford.CubicDirectionalDerivative
import Mathlib.RingTheory.Localization.FractionRing

/-! # The first-jet quotient of the analytic double-pole space -/

namespace MumfordUpstream.CubicAnalyticJets

open TrivSqZeroExt
open Mumford.Cubic (dualLift fst_dualLift snd_dualLift)
open scoped nonZeroDivisors

noncomputable section

abbrev MeromorphicGerm (n : ℕ) := FractionRing (OriginGerm n)

variable {n : ℕ}

abbrev germToMeromorphic : OriginGerm n →+* MeromorphicGerm n :=
  algebraMap (OriginGerm n) (MeromorphicGerm n)

private theorem germToMeromorphic_ne_zero {f : OriginGerm n} (hf : f ≠ 0) :
    germToMeromorphic f ≠ 0 := by
  intro h
  exact hf (IsFractionRing.injective (OriginGerm n) (MeromorphicGerm n) (h.trans (map_zero _).symm))

private def germDual (i : Fin n) : OriginGerm n →+* DualNumber (MeromorphicGerm n) where
  toFun f := dualLift (germToMeromorphic f) (germToMeromorphic (derivativeGerm i f))
  map_one' := by
    have h : derivativeGerm i (1 : OriginGerm n) = 0 := by
      simpa using derivativeGerm_const i 1
    apply TrivSqZeroExt.ext <;> simp [h]
  map_zero' := by
    have h : derivativeGerm i (0 : OriginGerm n) = 0 := by
      simpa using derivativeGerm_const i 0
    apply TrivSqZeroExt.ext <;> simp [h]
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp [derivativeGerm_add]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp only [fst_dualLift, fst_mul, map_mul]
    · simp only [snd_dualLift, snd_mul, fst_dualLift, derivativeGerm_mul, map_add, map_mul,
        smul_eq_mul, op_smul_eq_mul]
      ring

private def meromorphicDual (i : Fin n) : MeromorphicGerm n →+* DualNumber (MeromorphicGerm n) :=
  IsLocalization.lift (M := (OriginGerm n)⁰) (g := germDual i) fun s => by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    apply isUnit_iff_ne_zero.mpr
    change (dualLift (germToMeromorphic s) (germToMeromorphic (derivativeGerm i s))).fst ≠ 0
    rw [fst_dualLift]
    exact germToMeromorphic_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property)

private theorem meromorphicDual_of_holomorphic (i : Fin n) (a : OriginGerm n) :
    meromorphicDual i (germToMeromorphic a) =
      dualLift (germToMeromorphic a) (germToMeromorphic (derivativeGerm i a)) := by
  unfold meromorphicDual
  rw [IsLocalization.lift_eq]
  rfl

private theorem meromorphicDual_fst (i : Fin n) (a : MeromorphicGerm n) :
    (meromorphicDual i a).fst = a := by
  have h : (fstHom (MeromorphicGerm n) (MeromorphicGerm n) (MeromorphicGerm n)).toRingHom.comp
      (meromorphicDual i) = RingHom.id (MeromorphicGerm n) := by
    apply IsLocalization.ringHom_ext (OriginGerm n)⁰
    ext x
    change (meromorphicDual i (germToMeromorphic x)).fst = germToMeromorphic x
    rw [meromorphicDual_of_holomorphic, fst_dualLift]
  exact DFunLike.congr_fun h a

/-- The analytic coordinate derivative on the field of meromorphic germs. -/
def meromorphicDerivative (i : Fin n) (a : MeromorphicGerm n) : MeromorphicGerm n :=
  (meromorphicDual i a).snd

theorem derivative_simplePole (i : Fin n) (a f : OriginGerm n) (hf : f ≠ 0) :
    meromorphicDerivative i (germToMeromorphic a / germToMeromorphic f) =
      germToMeromorphic (f * derivativeGerm i a - derivativeGerm i f * a) / germToMeromorphic f ^ 2 := by
  let A := germToMeromorphic a
  let F := germToMeromorphic f
  have hF : F ≠ 0 := germToMeromorphic_ne_zero hf
  have h := congrArg (fun z : DualNumber (MeromorphicGerm n) => z.snd)
    (show meromorphicDual i (germToMeromorphic a) = meromorphicDual i (A / F) * meromorphicDual i F by
      rw [← map_mul, div_mul_cancel₀ _ hF])
  simp only [meromorphicDual_of_holomorphic i a, snd_dualLift, snd_mul, meromorphicDual_fst,
    show meromorphicDual i F = dualLift F (germToMeromorphic (derivativeGerm i f)) from
      meromorphicDual_of_holomorphic i f, fst_dualLift, snd_dualLift,
    smul_eq_mul, op_smul_eq_mul] at h
  change (meromorphicDual i (A / F)).snd = _
  rw [map_sub, map_mul, map_mul]
  change (meromorphicDual i (A / F)).snd = (F * _ - _ * A) / F ^ 2
  field_simp [hF] at h ⊢
  linear_combination -h

/-- Double poles whose numerators vanish at the singular point. -/
def doublePoleMap (f : OriginGerm 5) : originIdeal 5 →ₗ[ℂ] MeromorphicGerm 5 where
  toFun a := germToMeromorphic a.val / germToMeromorphic f ^ 2
  map_add' a b := by
    change germToMeromorphic (a.val + b.val) / _ = _
    rw [map_add, add_div]
  map_smul' c a := by
    change germToMeromorphic (c • a.val) / _ = c • (_ / _)
    simp [Algebra.smul_def, IsScalarTower.algebraMap_eq ℂ (OriginGerm 5) (MeromorphicGerm 5), mul_div_assoc]

theorem doublePoleMap_injective {f : OriginGerm 5} (hf : f ≠ 0) :
    Function.Injective (doublePoleMap f) := by
  intro a b h
  have hF : germToMeromorphic f ^ 2 ≠ 0 := pow_ne_zero _ (germToMeromorphic_ne_zero hf)
  change germToMeromorphic a.val / _ = germToMeromorphic b.val / _ at h
  have he : germToMeromorphic a.val = germToMeromorphic b.val := (div_left_inj' hF).mp h
  exact Subtype.ext (IsFractionRing.injective (OriginGerm 5) (MeromorphicGerm 5) he)

def doublePoleSpace (f : OriginGerm 5) : Submodule ℂ (MeromorphicGerm 5) := (doublePoleMap f).range

def numeratorToDoublePole {f : OriginGerm 5} (hf : f ≠ 0) :
    originIdeal 5 ≃ₗ[ℂ] doublePoleSpace f := LinearEquiv.ofInjective _ (doublePoleMap_injective hf)

def doublePoleJet {f : OriginGerm 5} (hf : f ≠ 0) : doublePoleSpace f →ₗ[ℂ] (Fin 4 → ℂ) :=
  pointJet.comp (numeratorToDoublePole hf).symm.toLinearMap

theorem doublePoleJet_surjective {f : OriginGerm 5} (hf : f ≠ 0) :
    Function.Surjective (doublePoleJet hf) := pointJet_surjective.comp (numeratorToDoublePole hf).symm.surjective

theorem doublePoleJet_on_numerator {f : OriginGerm 5} (hf : f ≠ 0) (a : originIdeal 5) :
    doublePoleJet hf (numeratorToDoublePole hf a) = pointJet a := by simp [doublePoleJet]

theorem doublePoleJet_eq_zero_iff {f : OriginGerm 5} (hf : f ≠ 0) (a : originIdeal 5) :
    doublePoleJet hf (numeratorToDoublePole hf a) = 0 ↔
      a.val ∈ (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2) := by
  rw [doublePoleJet_on_numerator, ← LinearMap.mem_ker, pointJet_ker]
  rfl

theorem doublePoleJet_quotient_finrank {f : OriginGerm 5} (hf : f ≠ 0) :
    Module.finrank ℂ (doublePoleSpace f ⧸ (doublePoleJet hf).ker) = 4 := by
  simpa using ((doublePoleJet hf).quotKerEquivOfSurjective (doublePoleJet_surjective hf)).finrank_eq

/-- At a singular equation, a simple pole has zero image in the double-pole jet quotient. -/
theorem simplePole_zero_jet {f : OriginGerm 5} (hf : f ≠ 0) (hsing : f ∈ (originIdeal 5) ^ 2)
    (a : OriginGerm 5) :
    ∃ p : doublePoleSpace f, p.val = germToMeromorphic a / germToMeromorphic f ∧ doublePoleJet hf p = 0 := by
  have hn : a * f ∈ (originIdeal 5) ^ 2 := ((originIdeal 5) ^ 2).mul_mem_left a hsing
  let b : originIdeal 5 := ⟨a * f, ((mem_originIdeal_sq_iff _).mp hn).1⟩
  refine ⟨numeratorToDoublePole hf b, ?_, ?_⟩
  · change germToMeromorphic (a * f) / _ = _
    rw [map_mul]
    field_simp [germToMeromorphic_ne_zero hf]
  · rw [doublePoleJet_on_numerator, ← LinearMap.mem_ker, pointJet_ker]
    exact (le_sup_right : (originIdeal 5) ^ 2 ≤ _) hn

/-- The covering-coordinate double pole is a derivative of the reciprocal germ. -/
theorem coveringPole_eq_half_derivative {f : OriginGerm 5} (hf : f ≠ 0)
    (hd : derivativeGerm (Fin.last 4) f = 2 * coordinate 5 (Fin.last 4)) :
    germToMeromorphic (coordinate 5 (Fin.last 4)) / germToMeromorphic f ^ 2 =
      (-1 / 2) * meromorphicDerivative (Fin.last 4) (germToMeromorphic f)⁻¹ := by
  have h := derivative_simplePole (Fin.last 4) 1 f hf
  rw [map_one, one_div, hd] at h
  have hz : derivativeGerm (Fin.last 4) (1 : OriginGerm 5) = 0 := by
    simpa using derivativeGerm_const (Fin.last 4) 1
  rw [h, hz, mul_zero, mul_one, zero_sub, map_neg, map_mul, map_ofNat]
  ring

#print axioms derivative_simplePole
#print axioms doublePoleJet_quotient_finrank
#print axioms simplePole_zero_jet
#print axioms coveringPole_eq_half_derivative

end

end MumfordUpstream.CubicAnalyticJets
