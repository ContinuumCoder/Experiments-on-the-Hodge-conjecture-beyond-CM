import Mumford.ProjectiveTopVolume
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A volume frame for the four-form numerator -/

namespace MumfordUpstream.CubicAnalyticPoleVolumeFrame

open Module

noncomputable section

set_option maxRecDepth 4096

set_option backward.isDefEq.respectTransparency false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private theorem determinant_inserted_in_basis (e : Basis (Fin 5) K E) (v : E) (p : Fin 5) :
    e.det (Fin.cons v (fun q => e (p.succAbove q))) = (-1 : K) ^ p.val * e.repr v p := by
  let x : Fin 5 → K := e.repr v
  let u : Fin 4 → (Fin 5 → K) := fun q => Pi.single (p.succAbove q) 1
  have hmat : e.toMatrix (Fin.cons v (fun q => e (p.succAbove q))) =
      Mumford.ProjectiveVolumeContraction.columnMatrix (Fin.cons x u) := by
    ext i j
    refine Fin.cases ?_ (fun q => ?_) j
    · rfl
    · change e.repr (e (p.succAbove q)) i = u q i
      rw [e.repr_self]
      change (Finsupp.single (p.succAbove q) 1 : Fin 5 →₀ K) i = _
      simp [u, Finsupp.single_apply, Pi.single_apply, eq_comm]
  change (e.toMatrix (Fin.cons v (fun q => e (p.succAbove q)))).det = _
  rw [hmat]
  exact Mumford.ProjectiveTopVolume.topVolume_coordinateTangents_at x p

private theorem volumeContraction_injective (e : Basis (Fin 5) K E) :
    Function.Injective (e.det.curryLeft) := by
  intro u v huv
  apply e.repr.injective
  apply Finsupp.ext
  intro p
  have h := congrArg (fun f : E [⋀^Fin 4]→ₗ[K] K => f (fun q => e (p.succAbove q))) huv
  change e.det (Fin.cons u (fun q => e (p.succAbove q))) =
    e.det (Fin.cons v (fun q => e (p.succAbove q))) at h
  rw [determinant_inserted_in_basis, determinant_inserted_in_basis] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

private theorem fourAlternating_finrank (e : Basis (Fin 5) K E) :
    Module.finrank K (E [⋀^Fin 4]→ₗ[K] K) = 5 := by
  let a := exteriorPower.alternatingMapLinearEquiv (R := K) (n := 4) (M := E) (N := K)
  change Module.finrank K (E [⋀^Fin 4]→ₗ[K] K) = 5
  rw [a.finrank_eq]
  change Module.finrank K (Module.Dual K (⋀[K]^4 E)) = 5
  rw [Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (e.exteriorPower 4)]
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- Contraction with the affine coordinate volume identifies vectors
with alternating four-forms, with the actual signs in the coordinate frame. -/
def volumeContraction (e : Basis (Fin 5) K E) : E ≃ₗ[K] (E [⋀^Fin 4]→ₗ[K] K) := by
  letI : FiniteDimensional K E := Module.Finite.of_basis e
  letI : FiniteDimensional K (⋀[K]^4 E) := Module.Finite.of_basis (e.exteriorPower 4)
  let a := exteriorPower.alternatingMapLinearEquiv (R := K) (n := 4) (M := E) (N := K)
  letI : FiniteDimensional K (E [⋀^Fin 4]→ₗ[K] K) := FiniteDimensional.of_injective a.toLinearMap a.injective
  have hr : Module.finrank K E = Module.finrank K (E [⋀^Fin 4]→ₗ[K] K) := by
    rw [fourAlternating_finrank e, Module.finrank_eq_card_basis e, Fintype.card_fin]
  exact LinearMap.linearEquivOfInjective e.det.curryLeft (volumeContraction_injective e) hr

theorem volumeContraction_apply (e : Basis (Fin 5) K E) (v : E) (w : Fin 4 → E) :
    volumeContraction e v w = e.det (Fin.cons v w) := rfl

theorem volumeContraction_coordinate (e : Basis (Fin 5) K E) (a : E [⋀^Fin 4]→ₗ[K] K) (p : Fin 5) :
    a (fun q => e (p.succAbove q)) = (-1 : K) ^ p.val * e.repr ((volumeContraction e).symm a) p := by
  rw [← determinant_inserted_in_basis, ← volumeContraction_apply, LinearEquiv.apply_symm_apply]

/-- A four-form pullback, with its scalar pole factor, induces the
corresponding weight-two transition on the volume-dual vector. -/
theorem volumeContraction_pullback
    (e f : Basis (Fin 5) K E) (T : E ≃ₗ[K] E) (a b : E [⋀^Fin 4]→ₗ[K] K)
    (t : K) (h : b.compLinearMap T.toLinearMap = t • a)
    (hdet : f.det (fun j => T (e j)) ≠ 0) :
    (volumeContraction f).symm b =
      (t / f.det (fun j => T (e j))) • T ((volumeContraction e).symm a) := by
  let m := f.det (fun j => T (e j))
  let v := (volumeContraction e).symm a
  let w := (volumeContraction f).symm b
  apply (volumeContraction f).injective
  rw [LinearEquiv.apply_symm_apply, map_smul]
  apply AlternatingMap.ext
  intro xs
  let ys : Fin 4 → E := fun j => T.symm (xs j)
  have hxs : xs = fun j => T (ys j) := (funext fun j => T.apply_symm_apply (xs j)).symm
  have hv := congrArg (fun f : E [⋀^Fin 4]→ₗ[K] K => f ys) h
  have hvol : f.det.compLinearMap T.toLinearMap = m • e.det := AlternatingMap.eq_smul_basis_det e _
  rw [hxs]
  change b (fun j => T (ys j)) = (t / m) * f.det (Fin.cons (T v) (fun j => T (ys j)))
  have he : (fun j => T ((Fin.cons v ys : Fin 5 → E) j)) =
      (Fin.cons (T v) (fun j => T (ys j)) : Fin 5 → E) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [← he]
  have hm := congrArg (fun f : E [⋀^Fin 5]→ₗ[K] K => f (Fin.cons v ys)) hvol
  change f.det (fun j => T ((Fin.cons v ys : Fin 5 → E) j)) = m * e.det (Fin.cons v ys) at hm
  rw [hm]
  change b (fun j => T (ys j)) = t * a ys at hv
  rw [hv]
  have ha : a ys = e.det (Fin.cons v ys) :=
    congrArg (fun f : E [⋀^Fin 4]→ₗ[K] K => f ys) ((volumeContraction e).apply_symm_apply a).symm
  rw [ha, ← mul_assoc, div_mul_cancel₀ t hdet]

#print axioms volumeContraction
#print axioms volumeContraction_pullback

end

end MumfordUpstream.CubicAnalyticPoleVolumeFrame
