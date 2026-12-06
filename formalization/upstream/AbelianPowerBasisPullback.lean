import MumfordUpstream.AbelianPowerBasis

/-! # The split basis vectors are actual factor pullbacks -/

namespace Mumford.AbelianPowerHodge

open CategoryTheory CartesianMonoidalCategory Module
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.Maps.IntrinsicLinearMaps
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.AbelianH1Product
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

private abbrev p₁ (A B : AbelianVariety) : (abelianProduct A B).toOver ⟶ A.toOver := fst A.toOver B.toOver
private abbrev p₂ (A B : AbelianVariety) : (abelianProduct A B).toOver ⟶ B.toOver := snd A.toOver B.toOver

private abbrev singleVector {A : AbelianVariety} {s : ℕ} (i : Fin s) (x : H1 A) : Fin s → H1 A := Pi.single i x

private theorem factorProjection_isMonHom (A : AbelianVariety) (n : ℕ) (i : Fin (n + 1)) :
    IsMonHom (factorProjection n (fun _ => A) i) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change IsMonHom (𝟙 A.toOver)
    infer_instance
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change IsMonHom (fst A.toOver (finiteProduct n fun _ => A).toOver)
      infer_instance
    · change IsMonHom (snd A.toOver (finiteProduct n fun _ => A).toOver ≫
        factorProjection n (fun _ => A) j)
      let := ih j
      infer_instance

/-- Genuine factor pullback occupies exactly its coordinate in the
weight-one Künneth comparison of the actual power. -/
theorem finiteProductH1Equiv_pullback_factor (A : AbelianVariety) (n : ℕ) (i : Fin (n + 1)) (x : H1 A) :
    finiteProductH1Equiv n (fun _ => A) (AbelianVariety.h1Pullback (factorProjection n (fun _ => A) i) x) =
      singleVector i x := by
  apply (finiteProductH1Equiv n (fun _ => A)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  symm
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change singleVector (0 : Fin 1) x 0 = AbelianVariety.h1Pullback (𝟙 A.toOver) x
    rw [show singleVector (0 : Fin 1) x 0 = x from Pi.single_eq_same _ _, h1Pullback_id, LinearMap.id_apply]
  | succ n ih =>
    let T := finiteProduct n fun _ => A
    let F := finiteProductH1Equiv n fun _ => A
    change AbelianVariety.h1Pullback (p₁ A T) (singleVector i x 0) +
      AbelianVariety.h1Pullback (p₂ A T) (F.symm (fun j => singleVector i x j.succ)) = _
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht : (fun j : Fin (n + 1) => singleVector (0 : Fin (n + 2)) x j.succ) = 0 := by
        funext j
        simp [singleVector]
      rw [ht, map_zero, map_zero, add_zero]
      rw [show singleVector (0 : Fin (n + 2)) x 0 = x from Pi.single_eq_same _ _]
      rfl
    · have h0 : singleVector j.succ x (0 : Fin (n + 2)) = 0 :=
        Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm x
      have ht : (fun k : Fin (n + 1) => singleVector j.succ x k.succ) = singleVector j x := by
        funext k
        by_cases h : k = j
        · subst k
          simp [singleVector]
        · simp [singleVector, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (Fin.succ_inj.mp h'))]
      rw [h0, map_zero, zero_add, ht]
      have h := ih j
      change F.symm (singleVector j x) = _ at h
      rw [h]
      let := factorProjection_isMonHom A n j
      change (AbelianVariety.h1Pullback (p₂ A T)).comp
        (AbelianVariety.h1Pullback (factorProjection n (fun _ => A) j)) x =
          AbelianVariety.h1Pullback (p₂ A T ≫ factorProjection n (fun _ => A) j) x
      rw [h1Pullback_comp]

variable {K α : Type*} [Field K] [Algebra ℚ K] [Fintype α]

private theorem powerH1Coordinates_pullback_factor (A : AbelianVariety) (r : ℕ)
    (b : Basis α K (K ⊗[ℚ] H1 A)) (i j : Fin (r + 1)) (a : α) (z : K ⊗[ℚ] H1 A) :
    powerH1Coordinates A r b (((AbelianVariety.h1Pullback (factorProjection r (fun _ => A) i)).baseChange K) z) (j, a) =
      if j = i then b.equivFun z a else 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply]
    rw [hx, hy]
    by_cases h : j = i <;> simp [h]
  | tmul k x =>
    rw [LinearMap.baseChange_tmul, powerH1Coordinates_tmul, finiteProductH1Equiv_pullback_factor]
    by_cases h : j = i
    · subst j
      simp [singleVector]
    · simp [singleVector, h]

/-- Each split word in the basis of the power is the actual Betti pullback
of the corresponding word along its indicated factor projection. -/
theorem powerH1Basis_eq_factorPullback (A : AbelianVariety) (r : ℕ)
    (b : Basis α K (K ⊗[ℚ] H1 A)) (i : Fin (r + 1)) (a : α) :
    powerH1Basis A r b (i, a) =
      ((AbelianVariety.h1Pullback (factorProjection r (fun _ => A) i)).baseChange K) (b a) := by
  classical
  apply (powerH1Coordinates A r b).injective
  funext ij
  rcases ij with ⟨j, c⟩
  have h : (powerH1Basis A r b).equivFun = powerH1Coordinates A r b := Basis.equivFun_ofEquivFun _
  rw [powerH1Coordinates_pullback_factor, ← h]
  change (powerH1Basis A r b).repr (powerH1Basis A r b (i, a)) (j, c) =
    if j = i then b.repr (b a) c else 0
  simp only [Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj, Ne.symm hj]

#print axioms powerH1Basis_eq_factorPullback

end

end Mumford.AbelianPowerHodge
