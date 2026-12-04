import Mumford.CubicToricAffineLocalization

/-! The spectra of the maximal chart rings are the polynomial charts
used for the Newton pullback equations. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 5900000

def maximalExponentEquiv (a : Fin 29) : faceMonoid a Finset.univ ≃+ (Fin 5 →₀ ℕ) where
  toFun u := Finsupp.equivFunOnFinite.symm (fun i => (chartCharacterPowers a u.val i).toNat)
  invFun n := ⟨chartCharacterOfPowers a (fun i => (n i : ℤ)),fun i _ => by
    rw [chartCharacterPowers_characterOfPowers]
    exact Int.natCast_nonneg _⟩
  left_inv u := by
    apply Subtype.ext
    have h : (fun i => ((chartCharacterPowers a u.val i).toNat : ℤ)) = chartCharacterPowers a u.val := by
      funext i
      exact Int.toNat_of_nonneg (u.property i (Finset.mem_univ i))
    change chartCharacterOfPowers a (fun i => ((chartCharacterPowers a u.val i).toNat : ℤ)) = u.val
    rw [h,chartCharacterOfPowers_characterPowers]
  right_inv n := by
    ext i
    change (chartCharacterPowers a (chartCharacterOfPowers a (fun j => (n j : ℤ))) i).toNat = n i
    rw [chartCharacterPowers_characterOfPowers]
    simp
  map_add' u v := by
    ext i
    change (chartCharacterPowers a (u.val+v.val) i).toNat =
      (chartCharacterPowers a u.val i).toNat + (chartCharacterPowers a v.val i).toNat
    unfold chartCharacterPowers
    rw [mulVec_add,Pi.add_apply]
    exact Int.toNat_add (u.property i (Finset.mem_univ i)) (v.property i (Finset.mem_univ i))

def chartPolynomialEquiv (a : Fin 29) : ChartRing a ≃+* MvPolynomial (Fin 5) ℂ :=
  AddMonoidAlgebra.mapDomainRingEquiv ℂ (maximalExponentEquiv a)

def positiveCharacterInFace (a : Fin 29) (S : Finset (Fin 5)) : (Fin 5 →₀ ℕ) →+ faceMonoid a S where
  toFun d := ⟨fun j => (d j : ℤ),fun i _ => by
    rw [chartCharacterPowers_eq_pairing]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩
  map_zero' := by
    apply Subtype.ext
    funext j
    rfl
  map_add' d e := by
    apply Subtype.ext
    funext j
    exact Int.natCast_add _ _

def chartPullbackRing (a : Fin 29) (S : Finset (Fin 5)) : MvPolynomial (Fin 5) ℂ →+* FaceRing a S :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (positiveCharacterInFace a S)

theorem chartPullbackRing_subface (a : Fin 29) {S T : Finset (Fin 5)} (h : S ⊆ T) :
    (faceToSubface a h).comp (chartPullbackRing a T) = chartPullbackRing a S := by
  unfold chartPullbackRing
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
  congr 1

private theorem chart_eq_basis_powers (a : Fin 29) (i k : Fin 5) :
    chartCharacterPowers a (fun j => (Finsupp.single k (1 : ℕ) j : ℤ)) i = ray ((chart a).point i) k := by
  rw [chartCharacterPowers_eq_pairing]
  unfold characterPairing
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · simp

/-- The map from the ambient affine space sends each source coordinate
to the same monomial as the analytic calculation. -/
theorem chartPullbackRing_X (a : Fin 29) (k : Fin 5) :
    chartPolynomialEquiv a (chartPullbackRing a Finset.univ (X k)) = monomialCoordinate a k := by
  change AddMonoidAlgebra.mapDomainRingEquiv ℂ (maximalExponentEquiv a)
    (AddMonoidAlgebra.mapDomainRingHom ℂ (positiveCharacterInFace a Finset.univ)
      (AddMonoidAlgebra.single (Finsupp.single k 1) 1)) = _
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply,AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.mapDomain (maximalExponentEquiv a)
    (AddMonoidAlgebra.single ((positiveCharacterInFace a Finset.univ) (Finsupp.single k 1)) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext i
  change (chartCharacterPowers a (fun j => (Finsupp.single k (1 : ℕ) j : ℤ)) i).toNat =
    ray ((chart a).point i) k
  rw [chart_eq_basis_powers]
  simp

#print axioms chartPullbackRing_X

end
end Mumford.Cubic.Toric
