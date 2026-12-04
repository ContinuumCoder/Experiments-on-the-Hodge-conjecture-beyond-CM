import Mumford.CubicEtalePrincipalQuotient
import Mumford.CubicEtaleKaehlerFrame
import Mathlib.Algebra.MvPolynomial.Rename

/-! Killing one polynomial variable leaves the polynomial ring in
the remaining coordinates, with a section preserving those variables. -/

namespace Mumford.Cubic

open MvPolynomial

noncomputable section
set_option maxHeartbeats 1000000

variable {K σ : Type*} [Field K]

abbrev TangentVariables (i : σ) := {j : σ // j ≠ i}

private def deleteNormal (i : σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial (TangentVariables i) K :=
  killCompl Subtype.val_injective

private def insertNormal (i : σ) :
    MvPolynomial (TangentVariables i) K →ₐ[K] MvPolynomial σ K :=
  rename Subtype.val

private theorem deleteNormal_X_self (i : σ) :
    deleteNormal (K := K) i (X i) = 0 := by
  classical
  have h : i ∉ Set.range (Subtype.val : TangentVariables i → σ) := by
    rintro ⟨j,hj⟩
    exact j.property hj
  rw [deleteNormal,killCompl,aeval_X,dif_neg h]

def normalQuotientTangentEquiv (i : σ) :
    hypersurfaceRing (X i : MvPolynomial σ K) ≃ₐ[K] MvPolynomial (TangentVariables i) K := by
  classical
  let R := MvPolynomial σ K
  let T := MvPolynomial (TangentVariables i) K
  let I : Ideal R := Ideal.span {X i}
  let q := Ideal.Quotient.mkₐ K I
  let p := deleteNormal (K := K) i
  let s := insertNormal (K := K) i
  let f : (R ⧸ I) →ₐ[K] T := Ideal.Quotient.liftₐ I p (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,deleteNormal_X_self,zero_mul])
  let g : T →ₐ[K] (R ⧸ I) := q.comp s
  have h : g.comp p = q := by
    apply algHom_ext
    intro j
    by_cases hji : j = i
    · subst j
      rw [AlgHom.comp_apply, deleteNormal_X_self,map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (X i)))).symm
    · let j' : TangentVariables i := ⟨j,hji⟩
      have he : s (X j') = X j := rename_X _ _
      rw [AlgHom.comp_apply,← he,show p (s (X j')) = X j' from killCompl_rename_app _ _]
      rfl
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.ext
    intro w
    change p (s w) = w
    exact killCompl_rename_app _ _
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro w
    exact AlgHom.congr_fun h w

def normalQuotientInsert (i : σ) :
    hypersurfaceRing (X i : MvPolynomial σ K) →ₐ[K] MvPolynomial σ K :=
  (insertNormal i).comp (normalQuotientTangentEquiv i).toAlgHom

theorem normalQuotientInsert_section (i : σ) (r : hypersurfaceRing (X i : MvPolynomial σ K)) :
    algebraMap (MvPolynomial σ K) _ (normalQuotientInsert i r) = r :=
  (normalQuotientTangentEquiv i).symm_apply_apply r

theorem normalQuotientInsert_coordinate (i j : σ) (hji : j ≠ i) :
    normalQuotientInsert (K := K) i (algebraMap (MvPolynomial σ K) (hypersurfaceRing (X i : MvPolynomial σ K))
      (X j)) = X j := by
  let j' : TangentVariables i := ⟨j,hji⟩
  change insertNormal i (deleteNormal i (X j)) = X j
  rw [← show insertNormal (K := K) i (X j') = X j from rename_X _ _,
    show deleteNormal (K := K) i (insertNormal i (X j')) = X j' from killCompl_rename_app _ _]

def normalQuotientKaehlerBasis (i : σ) :
    Module.Basis (TangentVariables i) (hypersurfaceRing (X i : MvPolynomial σ K))
      Ω[hypersurfaceRing (X i : MvPolynomial σ K)⁄K] := by
  let S := hypersurfaceRing (X i : MvPolynomial σ K)
  let T := MvPolynomial (TangentVariables i) K
  let e := (normalQuotientTangentEquiv (K := K) i).symm
  letI : Algebra T S := e.toRingEquiv.toRingHom.toAlgebra
  letI : IsScalarTower K T S := IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  let e' : T ≃ₐ[T] S := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ => rfl)
  letI : Algebra.Etale T S := Algebra.Etale.of_equiv e'
  exact etalePolynomialKaehlerBasis (σ := TangentVariables i) (K := K) (A := S)

theorem normalQuotientKaehler_free (i : σ) :
    Module.Free (hypersurfaceRing (X i : MvPolynomial σ K))
      Ω[hypersurfaceRing (X i : MvPolynomial σ K)⁄K] :=
  Module.Free.of_basis (normalQuotientKaehlerBasis i)

#print axioms normalQuotientTangentEquiv
#print axioms normalQuotientInsert_coordinate
#print axioms normalQuotientKaehler_free

end
end Mumford.Cubic
