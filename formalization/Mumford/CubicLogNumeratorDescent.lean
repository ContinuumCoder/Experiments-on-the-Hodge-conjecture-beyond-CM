import Mumford.CubicEtaleLogNumeratorLift
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.LinearAlgebra.Quotient.Defs

/-! Lifts of logarithmic numerators through a strict principal equation
descend through flat étale coordinates. -/

namespace Mumford.Cubic

open KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- On the actual principal quotients, the upper restriction is surjective
exactly when the base-changed lower restriction is surjective. -/
theorem strictLogNumeratorLift_etale_iff_lTensor
    {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.Etale A B] [Module.Free A Ω[A⁄K]]
    (q : ℕ) (g t : A) [Module.Free (hypersurfaceRing g) Ω[hypersurfaceRing g⁄K]] :
    Function.Surjective (logNumeratorRestriction (K := K)
      (B := hypersurfaceRing (algebraMap A B g)) q (algebraMap A B t)) ↔
    Function.Surjective ((logNumeratorRestriction (K := K) (B := hypersurfaceRing g) q t).lTensor B) := by
  let C := hypersurfaceRing g
  let T := hypersurfaceRing (algebraMap A B g)
  let : Algebra C T := hypersurfaceQuotientAlgebra (A := B) g
  let : IsScalarTower K C T := hypersurfaceQuotient_tower (K := K) (A := B) g
  let : IsScalarTower A C T := hypersurfaceQuotient_tower (K := A) (A := B) g
  let : Algebra.IsPushout A C B T := hypersurfaceQuotient_isPushout (A := B) g
  let : Algebra.IsPushout A B C T := Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout A C B T)
  let : Algebra.Etale C T := hypersurfaceQuotient_etale (A := B) g
  let M := logNumeratorLattice (K := K) q t
  let N := logNumeratorLattice (K := K) q (algebraMap A C t)
  let P := logNumeratorLattice (K := K) q (algebraMap A B t)
  let Q := logNumeratorLattice (K := K) q (algebraMap B T (algebraMap A B t))
  let Q' := logNumeratorLattice (K := K) q (algebraMap C T (algebraMap A C t))
  have hQ : Q' = Q := by
    change logNumeratorLattice q (algebraMap C T (algebraMap A C t)) =
      logNumeratorLattice q (algebraMap B T (algebraMap A B t))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  let a : M →ₗ[A] P := logNumeratorRestriction q t
  let b' : N →ₗ[C] Q' := logNumeratorRestriction q (algebraMap A C t)
  let e : Q' ≃ₗ[T] Q := LinearEquiv.ofEq _ _ hQ
  let b : N →ₗ[A] Q := (e.toLinearMap.restrictScalars A).comp (b'.restrictScalars A)
  let f : M →ₗ[A] N := logNumeratorRestriction q t
  let j : P →ₗ[B] Q := logNumeratorRestriction q (algebraMap A B t)
  have hb' : IsBaseChange T b' := logNumeratorRestriction_isBaseChange (K := K) (B := T) q _
  have hb : IsBaseChange B b := by
    refine IsBaseChange.of_equiv ((Algebra.IsPushout.cancelBaseChange A B C T N).symm ≪≫ₗ
      (hb'.equiv.trans e).restrictScalars B) ?_
    intro w
    simp only [LinearEquiv.trans_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul,
      map_one, LinearEquiv.restrictScalars_apply, IsBaseChange.equiv_tmul, one_smul]
    rfl
  have ha : IsBaseChange B a := logNumeratorRestriction_isBaseChange (K := K) (B := B) q t
  have hs (w : M) : b (f w) = j (a w) := by
    apply Subtype.ext
    have he (z : Q') : (e z).val = z.val := LinearEquiv.coe_ofEq_apply hQ z
    change (e (b' (f w))).val = (j (a w)).val
    rw [he]
    change coefficientExteriorMap K C T q (coefficientExteriorMap K A C q w.val) =
      coefficientExteriorMap K B T q (coefficientExteriorMap K A B q w.val)
    rw [coefficientExteriorMap_comp_apply (K := K) (B := C),
      coefficientExteriorMap_comp_apply (K := K) (B := B)]
  have hTensor (w : B ⊗[A] M) : hb.equiv (f.lTensor B w) = j (ha.equiv w) := by
    refine TensorProduct.inductionOn w (fun b₀ m => ?_) (fun x y hx hy => ?_)
    · simp only [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, map_smul, hs]
    · simp only [map_add, hx, hy]
  change Function.Surjective j ↔ Function.Surjective (f.lTensor B)
  constructor
  · intro hj w
    obtain ⟨z,hz⟩ := hj (hb.equiv w)
    refine ⟨ha.equiv.symm z, hb.equiv.injective ?_⟩
    rw [hTensor, LinearEquiv.apply_symm_apply, hz]
  · intro hSurj z
    obtain ⟨w,hw⟩ := hSurj (hb.equiv.symm z)
    refine ⟨ha.equiv w, ?_⟩
    rw [← hTensor, hw, LinearEquiv.apply_symm_apply]

/-- Surjectivity through a principal strict equation descends from a
faithfully flat étale chart. -/
theorem strictLogNumeratorLift_of_faithfullyFlatEtale
    {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.Etale A B] [Module.FaithfullyFlat A B] [Module.Free A Ω[A⁄K]]
    (q : ℕ) (g t : A) [Module.Free (hypersurfaceRing g) Ω[hypersurfaceRing g⁄K]]
    (h : Function.Surjective (logNumeratorRestriction (K := K)
      (B := hypersurfaceRing (algebraMap A B g)) q (algebraMap A B t))) :
    Function.Surjective (logNumeratorRestriction (K := K) (B := hypersurfaceRing g) q t) := by
  let M := logNumeratorLattice (K := K) q t
  let N := (logNumeratorLattice (K := K) q (algebraMap A (hypersurfaceRing g) t)).restrictScalars A
  let : AddCommGroup (↥N) := N.addCommGroup
  let : Module A (↥N) := N.module
  let f : M →ₗ[A] N := logNumeratorRestriction q t
  have hSurj : Function.Surjective (f.lTensor B) :=
    (strictLogNumeratorLift_etale_iff_lTensor (K := K) (B := B) q g t).mp h
  let I := LinearMap.range f
  let p : N →ₗ[A] N ⧸ I := Submodule.mkQ (R := A) (M := ↥N) I
  have hZero (w : B ⊗[A] M) : (p.lTensor B) (f.lTensor B w) = 0 := by
    refine TensorProduct.inductionOn w ?_ ?_
    · intro r v
      have hv : p (f v) = 0 := (Submodule.Quotient.mk_eq_zero (p := I)).mpr (LinearMap.mem_range_self f v)
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hv, TensorProduct.tmul_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, add_zero]
  intro w
  obtain ⟨v,hv⟩ := hSurj ((1 : B) ⊗ₜ[A] w)
  have hp : ((1 : B) ⊗ₜ[A] (p w)) = 0 := by
    exact (LinearMap.lTensor_tmul B p (1 : B) w).symm.trans
      ((congrArg (p.lTensor B) hv.symm).trans (hZero v))
  have hInj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) (N ⧸ I)
  have hw : p w = 0 := hInj (hp.trans (map_zero _).symm)
  exact (Submodule.Quotient.mk_eq_zero (p := I)).mp hw

/-- Surjectivity through a principal strict equation persists after any
étale base change, in particular after restriction to a principal open. -/
theorem strictLogNumeratorLift_of_etaleBaseChange
    {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.Etale A B] [Module.Free A Ω[A⁄K]]
    (q : ℕ) (g t : A) [Module.Free (hypersurfaceRing g) Ω[hypersurfaceRing g⁄K]]
    (h : Function.Surjective (logNumeratorRestriction (K := K) (B := hypersurfaceRing g) q t)) :
    Function.Surjective (logNumeratorRestriction (K := K)
      (B := hypersurfaceRing (algebraMap A B g)) q (algebraMap A B t)) := by
  refine (strictLogNumeratorLift_etale_iff_lTensor (K := K) (B := B) q g t).mpr ?_
  intro w
  refine TensorProduct.inductionOn w ?_ ?_
  · intro r v
    obtain ⟨u,hu⟩ := h v
    exact ⟨r ⊗ₜ[A] u, by rw [LinearMap.lTensor_tmul, hu]⟩
  · intro v w hv hw
    obtain ⟨v',hv'⟩ := hv
    obtain ⟨w',hw'⟩ := hw
    exact ⟨v'+w', by rw [map_add, hv', hw']⟩

#print axioms strictLogNumeratorLift_of_faithfullyFlatEtale
#print axioms strictLogNumeratorLift_of_etaleBaseChange

end
end Mumford.Cubic
