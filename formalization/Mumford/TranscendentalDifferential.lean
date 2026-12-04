import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.Basic

/-! In a finitely generated field extension of characteristic zero, a
transcendental element has a nonzero universal differential. The proof
extends the first-order deformation of the coordinate on the rational line. -/

namespace Mumford.KaehlerDifferential

open TrivSqZeroExt
open scoped KaehlerDifferential nonZeroDivisors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Algebra.EssFiniteType K L]

private def dualCoordinate (x : L) : DualNumber L := ⟨x,1⟩

private abbrev scalarPart : DualNumber L →ₐ[K] L := (fstHom L L L).restrictScalars K

private theorem scalarPart_dualEvaluation (x : L) (p : Polynomial K) :
    scalarPart (K := K) (Polynomial.aeval (dualCoordinate x) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply]
  rfl

private theorem dualEvaluation_unit (x : L) (hx : Transcendental K x) (p : (Polynomial K)⁰) :
    IsUnit (Polynomial.aeval (dualCoordinate x) p.val) := by
  rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
  change scalarPart (K := K) (Polynomial.aeval (dualCoordinate x) p.val) ≠ 0
  rw [scalarPart_dualEvaluation]
  intro h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp p.property) ((transcendental_iff_injective.mp hx) (h.trans (map_zero _).symm))

private def dualRationalCoordinate (x : L) (hx : Transcendental K x) : RatFunc K →ₐ[K] DualNumber L :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (Polynomial K)) (dualEvaluation_unit x hx)

private theorem dualRationalCoordinate_X (x : L) (hx : Transcendental K x) :
    dualRationalCoordinate x hx (RatFunc.X : RatFunc K) = dualCoordinate x := by
  rw [← RatFunc.algebraMap_X, dualRationalCoordinate, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact Polynomial.aeval_X _

private theorem scalarKernel_nilpotent (p : DualNumber L →+* L)
    (hp : ∀ z, p z = z.fst) : IsNilpotent (RingHom.ker p) := by
  refine ⟨2, ?_⟩
  have hmul : RingHom.ker p * RingHom.ker p = ⊥ := by
    apply bot_unique
    rw [Ideal.mul_le]
    intro a ha b hb
    have h₁ : a.fst = 0 := (hp a).symm.trans (RingHom.mem_ker.mp ha)
    have h₂ : b.fst = 0 := (hp b).symm.trans (RingHom.mem_ker.mp hb)
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext
    · simp [fst_mul,h₁]
    · simp [snd_mul,h₁,h₂]
  exact (pow_two (RingHom.ker p)).trans hmul

/-- A derivation differentiating a chosen transcendental element to one. -/
theorem exists_derivation_apply_one (x : L) (hx : Transcendental K x) :
    ∃ d : Derivation K L L, d x = 1 := by
  let F := RatFunc K
  let g : F →ₐ[K] DualNumber L := dualRationalCoordinate x hx
  let r : F →ₐ[K] L := (scalarPart (K := K)).comp g
  let : Algebra F L := r.toRingHom.toAlgebra
  let : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun a => (r.commutes a).symm
  let : Algebra F (DualNumber L) := g.toRingHom.toAlgebra
  let : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp K F L
  let : Algebra.FormallySmooth F L := Algebra.FormallySmooth.of_perfectField
  let p : DualNumber L →ₐ[F] L := ⟨(scalarPart (K := K)).toRingHom, fun _ => rfl⟩
  have hp : Function.Surjective p := fun a => ⟨inl a, rfl⟩
  have hnil := scalarKernel_nilpotent p.toRingHom (fun _ => rfl)
  let ℓ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id F L) p hp hnil
  have hfst (z : L) : (ℓ z).fst = z := Algebra.FormallySmooth.liftOfSurjective_apply _ _ hp hnil z
  let f : L →ₐ[K] DualNumber L := ⟨ℓ.toRingHom, fun a => by
    change ℓ (algebraMap K L a) = _
    rw [IsScalarTower.algebraMap_apply K F L, ℓ.commutes]
    exact g.commutes a⟩
  have hbase (a : K) : algebraMap K (DualNumber L) a = inl (algebraMap K L a) := rfl
  let d : Derivation K L L :=
    { toFun := fun z => (f z).snd
      map_add' a b := by
        change (f (a+b)).snd = (f a).snd + (f b).snd
        have h : f (a+b) = f a + f b := map_add f a b
        rw [h,snd_add]
      map_smul' a z := by
        change (f (a • z)).snd = a • (f z).snd
        have h : f (algebraMap K L a * z) = f (algebraMap K L a) * f z := map_mul f _ _
        have h' : f (algebraMap K L a) = algebraMap K (DualNumber L) a := f.commutes a
        rw [Algebra.smul_def, h, h', hbase, snd_mul]
        simp [Algebra.smul_def,smul_eq_mul]
      map_one_eq_zero' := by
        change (f 1).snd = 0
        have h : f 1 = 1 := map_one f
        rw [h,snd_one]
      leibniz' a b := by
        change (f (a*b)).snd = a • (f b).snd + b • (f a).snd
        have h : f (a*b) = f a * f b := map_mul f a b
        rw [h,snd_mul]
        change (ℓ a).fst • (f b).snd + MulOpposite.op (ℓ b).fst • (f a).snd = _
        rw [hfst, hfst]
        simp [smul_eq_mul, op_smul_eq_mul, mul_comm] }
  have hX : (algebraMap F L (RatFunc.X : F)) = x := by
    change scalarPart (K := K) (g (RatFunc.X : F)) = x
    rw [show g (RatFunc.X : F) = dualCoordinate x from dualRationalCoordinate_X x hx]
    rfl
  refine ⟨d,?_⟩
  change (ℓ x).snd = 1
  rw [← hX, ℓ.commutes]
  change (g (RatFunc.X : F)).snd = 1
  rw [show g (RatFunc.X : F) = dualCoordinate x from dualRationalCoordinate_X x hx]
  rfl

/-- Vanishing of a universal differential forces algebraicity. -/
theorem isAlgebraic_of_D_eq_zero (x : L) (h : KaehlerDifferential.D K L x = 0) : IsAlgebraic K x := by
  by_contra htrans
  obtain ⟨δ,hδ⟩ := exists_derivation_apply_one x htrans
  have hzero := congrArg δ.liftKaehlerDifferential h
  simp only [Derivation.liftKaehlerDifferential_comp_D, map_zero, hδ] at hzero
  exact one_ne_zero hzero

#print axioms exists_derivation_apply_one
#print axioms isAlgebraic_of_D_eq_zero

end

end Mumford.KaehlerDifferential
