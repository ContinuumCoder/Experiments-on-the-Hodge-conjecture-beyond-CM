import Mumford.CubicPolynomialNormalCoordinate
import Mumford.CubicLogNumeratorFlat
import Mathlib.RingTheory.Etale.Weakly

/-! Logarithmic forms along the retained boundary admit local lifts
from the strict hypersurface through a pointed étale coordinate map. -/

namespace Mumford.Cubic

open MvPolynomial KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open scoped TensorProduct

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem coefficientExteriorMap_comp_apply {K A B C : Type*}
    [CommRing K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower K A B] [IsScalarTower K B C] [IsScalarTower K A C] [IsScalarTower A B C]
    (q : ℕ) (w : ⋀[A]^q Ω[A⁄K]) :
    coefficientExteriorMap K B C q (coefficientExteriorMap K A B q w) =
      coefficientExteriorMap K A C q w := by
  have hD :
      ((KaehlerDifferential.map K K B C).restrictScalars A).comp (KaehlerDifferential.map K K A B) =
        KaehlerDifferential.map K K A C := by
    rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (span_range_derivation K A)]
    rintro ⟨_,⟨a,rfl⟩⟩
    simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,map_D,← IsScalarTower.algebraMap_apply]
  have hExt : ((coefficientExteriorMap K B C q).restrictScalars A).comp (coefficientExteriorMap K A B q) =
      coefficientExteriorMap K A C q := by
    rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span A q Ω[A⁄K])]
    rintro ⟨_,⟨v,rfl⟩⟩
    simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,coefficientExteriorMap_mk]
    congr 1
    funext i
    exact LinearMap.congr_fun hD (v i)
  exact LinearMap.congr_fun hExt w

private theorem logNumeratorRestriction_surjective_of_etale_generators {K S A B : Type*}
    [CommRing K] [CommRing S] [CommRing A] [CommRing B]
    [Algebra K S] [Algebra K A] [Algebra K B] [Algebra S A] [Algebra S B] [Algebra A B]
    [IsScalarTower K S A] [IsScalarTower K S B] [IsScalarTower K A B] [IsScalarTower S A B]
    [Algebra.Etale S B] [Module.Free S Ω[S⁄K]]
    (hs : Function.Surjective (algebraMap A B)) (q : ℕ) (t : S) :
    Function.Surjective (logNumeratorRestriction (K := K) (B := B) q (algebraMap S A t)) := by
  let L := logNumeratorLattice (K := K) q (algebraMap S B t)
  let L' := logNumeratorLattice (K := K) q (algebraMap A B (algebraMap S A t))
  let f : logNumeratorLattice (K := K) q (algebraMap S A t) →ₗ[A] L' := logNumeratorRestriction q _
  let h := logNumeratorRestriction_isBaseChange (K := K) (A := S) (B := B) q t
  let e := h.equiv
  have hTrans : L = L' := by
    dsimp [L,L']
    rw [← IsScalarTower.algebraMap_apply]
  have lift (z : B ⊗[S] logNumeratorLattice (K := K) q t) : ∃ w, (f w).val = (e z).val := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp⟩
    | tmul s v =>
      obtain ⟨a,ha⟩ := hs s
      let v' := logNumeratorRestriction (K := K) (A := S) (B := A) q t v
      refine ⟨a • v', ?_⟩
      change (f (a • v')).val = (h.equiv (s ⊗ₜ[S] v)).val
      rw [h.equiv_tmul,map_smul,Submodule.coe_smul_of_tower,Submodule.coe_smul]
      change a • (f v').val = s • (coefficientExteriorMap K S B q v.val)
      rw [← algebraMap_smul B,ha]
      congr 1
      exact coefficientExteriorMap_comp_apply (K := K) (B := A) q v.val
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨w₁,hw₁⟩ := h₁
      obtain ⟨w₂,hw₂⟩ := h₂
      exact ⟨w₁+w₂,by rw [map_add,map_add,Submodule.coe_add,Submodule.coe_add,hw₁,hw₂]⟩
  intro v
  let v' : L := ⟨v.val,hTrans.symm ▸ v.property⟩
  obtain ⟨w,hw⟩ := lift (e.symm v')
  refine ⟨w,Subtype.ext ?_⟩
  change (f w).val = v'.val
  simpa only [LinearEquiv.apply_symm_apply] using hw

theorem etaleLogNumeratorRestriction_surjective {K σ A : Type*} [Field K]
    [CommRing A] [Algebra K A] [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
    [Algebra.Etale (MvPolynomial σ K) A] (i : σ) (E : Finset σ) (hi : i ∉ E) (q : ℕ) :
    Function.Surjective (logNumeratorRestriction (K := K)
      (B := hypersurfaceRing (algebraMap (MvPolynomial σ K) A (X i))) q
      (algebraMap (MvPolynomial σ K) A (∏ j ∈ E, X j))) := by
  classical
  let R := MvPolynomial σ K
  let g := algebraMap R A (X i)
  let S := hypersurfaceRing (X i : R)
  let B := hypersurfaceRing g
  let s := normalQuotientInsert (K := K) i
  letI sB : Algebra S B := hypersurfaceQuotientAlgebra (A := A) (X i : R)
  letI : IsScalarTower K S B := hypersurfaceQuotient_tower (K := K) (A := A) (X i : R)
  letI : Algebra S A := ((algebraMap R A).comp s.toRingHom).toAlgebra
  letI : SMul S B := sB.toSMul
  letI : SMul A B := (inferInstance : Algebra A B).toSMul
  letI : IsScalarTower K S A := IsScalarTower.of_algebraMap_eq (R := K) (S := S) (A := A) (fun r => by
    change algebraMap K A r = algebraMap R A (s (algebraMap K S r))
    rw [s.commutes,← IsScalarTower.algebraMap_apply])
  letI : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq (R := S) (S := A) (A := B) (fun r => by
    obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span ({X i} : Set R)) r
    subst r
    change (algebraMap A B) (algebraMap R A p) = (algebraMap A B) (algebraMap R A (s (algebraMap R S p)))
    have h := normalQuotientInsert_section (K := K) i (algebraMap R S p)
    obtain ⟨v,hv⟩ : ∃ v : R, p - s (algebraMap R S p) = X i * v := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (algebraMap R S) (p - s (algebraMap R S p)) = 0
      rw [map_sub,h,sub_self]
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub,hv,map_mul,map_mul]
    have hG : algebraMap A B g = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
    rw [hG,zero_mul])
  letI : Algebra.Etale S B := hypersurfaceQuotient_etale (A := A) (X i : R)
  letI : Module.Free S Ω[S⁄K] := normalQuotientKaehler_free i
  let t : S := ∏ j ∈ E, algebraMap R S (X j)
  have hT : algebraMap S A t = algebraMap R A (∏ j ∈ E, X j) := by
    change algebraMap R A (s t) = _
    congr 1
    rw [show s t = ∏ j ∈ E, s (algebraMap R S (X j)) from map_prod s _ _]
    apply Finset.prod_congr rfl
    intro j hj
    exact normalQuotientInsert_coordinate (K := K) i j (fun h => hi (h ▸ hj))
  rw [← hT]
  exact logNumeratorRestriction_surjective_of_etale_generators (K := K)
    (S := S) (A := A) (B := B) Ideal.Quotient.mk_surjective q t

def etaleNormalQuotientKaehlerBasis {K σ A : Type*} [Field K]
    [CommRing A] [Algebra K A] [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
    [Algebra.Etale (MvPolynomial σ K) A] (i : σ) :
    Module.Basis (TangentVariables i) (hypersurfaceRing (algebraMap (MvPolynomial σ K) A (X i)))
      Ω[hypersurfaceRing (algebraMap (MvPolynomial σ K) A (X i))⁄K] := by
  let R := MvPolynomial σ K
  let S := hypersurfaceRing (X i : R)
  let B := hypersurfaceRing (algebraMap R A (X i))
  letI : Algebra S B := hypersurfaceQuotientAlgebra (A := A) (X i : R)
  letI : IsScalarTower K S B := hypersurfaceQuotient_tower (K := K) (A := A) (X i : R)
  letI : Algebra.Etale S B := hypersurfaceQuotient_etale (A := A) (X i : R)
  exact (KaehlerDifferential.isBaseChange_of_formallyEtale K S B).basis (normalQuotientKaehlerBasis i)

#print axioms coefficientExteriorMap_comp_apply
#print axioms etaleLogNumeratorRestriction_surjective
#print axioms etaleNormalQuotientKaehlerBasis

end
end Mumford.Cubic
