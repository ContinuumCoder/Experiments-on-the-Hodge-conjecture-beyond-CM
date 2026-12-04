import MumfordUpstream.GaussianWeierstrassPointQuotient
import Mathlib.Data.Fin.Fin2

/-! Continuous rotations and permutations on the branch-free ordered product. -/

namespace MumfordUpstream.GaussianWeierstrassPointQuotient

open Mumford.Cubic Mumford.CyclicPeriodField Topology
open MumfordUpstream.GaussianBoundaryParameter
open scoped BigOperators

noncomputable section

abbrev OrderedRotations := Equiv.Perm (Fin 3) × (Fin 4 → Fin 4)

private def extendPerm (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.lastCases (Fin.last 3) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last 3) (fun i => (σ.symm i).castSucc)
  left_inv := Fin.lastCases (by simp only [Fin.lastCases_last])
    (fun i => by simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply])
  right_inv := Fin.lastCases (by simp only [Fin.lastCases_last])
    (fun i => by simp only [Fin.lastCases_castSucc, Equiv.apply_symm_apply])

@[simp] private theorem extendPerm_last (σ : Equiv.Perm (Fin 3)) :
    extendPerm σ (Fin.last 3) = Fin.last 3 := rfl

@[simp] private theorem extendPerm_castSucc (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    extendPerm σ i.castSucc = (σ i).castSucc := by simp [extendPerm]

private theorem extendPerm_trans (σ τ : Equiv.Perm (Fin 3)) (i : Fin 4) :
    extendPerm (σ.trans τ) i = extendPerm τ (extendPerm σ i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [extendPerm_last, extendPerm_last, extendPerm_last]
  · simp only [extendPerm_castSucc, Equiv.trans_apply]

private theorem roots_permute (r : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 3)) (i : Fin 4) :
    permuteRoots r σ i = r (extendPerm σ i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [permuteRoots, Fin.lastCases_last, extendPerm_last]
  · rw [permuteRoots, Fin.lastCases_castSucc, extendPerm_castSucc]

private abbrev phase (j : Fin 4) := Complex.I ^ j.val

private theorem phase_add (j k : Fin 4) : phase (j + k) = phase j * phase k := by
  change Complex.I ^ ((j + k).val) = Complex.I ^ j.val * Complex.I ^ k.val
  rw [Fin.val_add, ← pow_add]
  nth_rw 2 [← Nat.mod_add_div (j.val + k.val) 4]
  rw [pow_add, pow_mul, Complex.isPrimitiveRoot_I.pow_eq_one, one_pow, mul_one]

private def totalPhase (j : Fin 4 → Fin 4) : ℂ := ∏ i, phase (j i)

private theorem totalPhase_eq (j : Fin 4 → Fin 4) :
    totalPhase j = Complex.I ^ (∑ i, (j i).val) :=
  Finset.prod_pow_eq_pow_sum _ _ _

private theorem totalPhase_sq (j : Fin 4 → Fin 4) :
    totalPhase j ^ 2 = (-1 : ℂ) ^ (∑ i, (j i).val) := by
  rw [totalPhase_eq, ← pow_mul, Nat.mul_comm, pow_mul, Complex.I_sq]

private theorem totalPhase_translate (σ : Equiv.Perm (Fin 3)) (j k : Fin 4 → Fin 4) :
    totalPhase (fun i => j i + k (extendPerm σ i)) = totalPhase j * totalPhase k := by
  simp only [totalPhase, phase_add, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp (extendPerm σ) (fun i => phase (k i))]

/-- Reindexing all permutations and rotations after applying a fixed one. -/
def translateRotation (g : OrderedRotations) : OrderedRotations ≃ OrderedRotations where
  toFun := fun h => (h.1.trans g.1, fun i => h.2 i + g.2 (extendPerm h.1 i))
  invFun := fun h =>
    let σ := h.1.trans g.1.symm
    (σ, fun i => h.2 i - g.2 (extendPerm σ i))
  left_inv := by
    intro h
    have he : (h.1.trans g.1).trans g.1.symm = h.1 := by ext i; simp
    exact Prod.ext he (funext fun i => by simp [he])
  right_inv := by
    intro h
    have he : (h.1.trans g.1.symm).trans g.1 = h.1 := by ext i; simp
    exact Prod.ext he (funext fun i => by simp)

private theorem translateRotation_apply (g h : OrderedRotations) :
    translateRotation g h = (h.1.trans g.1, fun i => h.2 i + g.2 (extendPerm h.1 i)) := rfl

variable {p : IncidenceIndex → ℂ}

/-- Reindexing all rotations includes the stabilizer multiplicity of an
ordered point with repeated parameters. -/
theorem rotatedPoint_translate (a : OrderedOpen p) (g h : OrderedRotations) :
    rotatedPoint (rotatedPoint a g.1 g.2) h.1 h.2 =
      rotatedPoint a (translateRotation g h).1 (translateRotation g h).2 := by
  rw [translateRotation_apply]
  let j : Fin 4 → Fin 4 := fun i => h.2 i + g.2 (extendPerm h.1 i)
  have hroot (i : Fin 4) : coveringRoots (rotatedPoint (rotatedPoint a g.1 g.2) h.1 h.2) i =
      coveringRoots (rotatedPoint a (h.1.trans g.1) j) i := by
    simp only [rotatedPoint_roots, roots_permute, extendPerm_trans, j]
    change phase (h.2 i) * (phase (g.2 (extendPerm h.1 i)) *
        coveringRoots a (extendPerm g.1 (extendPerm h.1 i))) =
      phase (h.2 i + g.2 (extendPerm h.1 i)) * coveringRoots a (extendPerm g.1 (extendPerm h.1 i))
    rw [phase_add, mul_assoc]
  have hphase := totalPhase_translate h.1 h.2 g.2
  refine Prod.ext (funext fun i => Subtype.ext (Prod.ext rfl ?_)) (Prod.ext ?_ ?_)
  · simpa only [coveringRoots, Fin.lastCases_castSucc, j] using hroot i.castSucc
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change (-1 : ℂ) ^ (∑ i, (h.2 i).val) * ((-1 : ℂ) ^ (∑ i, (g.2 i).val) * a.2.1.val.1) =
        (-1 : ℂ) ^ (∑ i, (j i).val) * a.2.1.val.1
      rw [← totalPhase_sq h.2, ← totalPhase_sq g.2, ← totalPhase_sq j, hphase, mul_pow, mul_assoc]
    · change Complex.I ^ (∑ i, (h.2 i).val) * (Complex.I ^ (∑ i, (g.2 i).val) * a.2.1.val.2) =
        Complex.I ^ (∑ i, (j i).val) * a.2.1.val.2
      rw [← totalPhase_eq h.2, ← totalPhase_eq g.2, ← totalPhase_eq j, hphase, mul_assoc]
  · refine Subtype.ext (Prod.ext rfl ?_)
    simpa only [coveringRoots, Fin.lastCases_last, j] using hroot (Fin.last 3)

theorem continuous_rotatedPoint (g : OrderedRotations) :
    Continuous (fun a : OrderedOpen p => rotatedPoint a g.1 g.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    let r : OrderedOpen p → unbranchedCover .gaussian p := fun a => a.1 (g.1 i)
    have hr : Continuous (fun a => (r a).val) :=
      continuous_subtype_val.comp ((continuous_apply (g.1 i)).comp continuous_fst)
    simp only [permuteRoots, Fin.lastCases_castSucc, coveringRoots]
    change Continuous (fun a => ((r a).val.1, Complex.I ^ (g.2 i.castSucc).val * (r a).val.2))
    exact hr.fst.prodMk (continuous_const.mul hr.snd)
  · apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have he : Continuous (fun a : OrderedOpen p => a.2.1.val) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      exact (continuous_const.mul he.fst).prodMk (continuous_const.mul he.snd)
    · apply Continuous.subtype_mk
      have he : Continuous (fun a : OrderedOpen p => a.2.2.val) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      simp only [permuteRoots, Fin.lastCases_last, coveringRoots]
      exact he.fst.prodMk (continuous_const.mul he.snd)

#print axioms rotatedPoint_translate
#print axioms continuous_rotatedPoint

end

end MumfordUpstream.GaussianWeierstrassPointQuotient
