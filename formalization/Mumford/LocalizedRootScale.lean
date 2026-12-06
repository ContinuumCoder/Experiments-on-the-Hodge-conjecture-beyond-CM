import Mumford.LocalizedQuadraticCover

/-! Rescaling the root coordinate by a factor of the inverted boundary
equation gives an isomorphism of the marked quadratic covers. -/

namespace Mumford.QuadraticCover

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

private abbrev S (a d : A) := LocalizedRootAlgebra a d
private abbrev base (a d : A) := algebraMap A (S a d)

private def boundaryUnit (a d u : A) (h : u ∣ d) : (S a d)ˣ :=
  (isUnit_of_dvd_unit (map_dvd (base a d) h) (localizedBase_isUnit a d)).unit

private theorem boundaryUnit_val (a d u : A) (h : u ∣ d) :
    (boundaryUnit a d u h : S a d) = base a d u :=
  (isUnit_of_dvd_unit (map_dvd (base a d) h) (localizedBase_isUnit a d)).unit_spec

private abbrev baseAlg (a d : A) : A →ₐ[K] S a d := Algebra.algHom K A _

private def scaleDown (a b d u : A) (h : a = u^2*b) : S a d →ₐ[K] S b d :=
  localizedRootLift a d (baseAlg b d) (base b d u * localizedRoot b d)
    (by
      change (base b d u * localizedRoot b d)^2 = base b d a
      rw [mul_pow, localizedRoot_sq, h, map_mul, map_pow])
    (localizedBase_isUnit b d)

private theorem scaleDown_base (a b d u : A) (h : a = u^2*b) (x : A) :
    scaleDown (K := K) a b d u h (base a d x) = base b d x :=
  localizedRootLift_base a d (baseAlg b d) _ _ _ x

private theorem scaleDown_root (a b d u : A) (h : a = u^2*b) :
    scaleDown (K := K) a b d u h (localizedRoot a d) = base b d u * localizedRoot b d :=
  localizedRootLift_root a d (baseAlg b d) _ _ _

private def scaleUp (a b d u : A) (h : a = u^2*b) (hd : u ∣ d) : S b d →ₐ[K] S a d := by
  let U := boundaryUnit a d u hd
  have hs : ((↑U⁻¹ : S a d) * localizedRoot a d)^2 = base a d b := by
    have hU : (↑U : S a d) = base a d u := boundaryUnit_val a d u hd
    have hA : base a d a = base a d u ^ 2 * base a d b := by
      exact (congrArg (base a d) h).trans (by rw [map_mul, map_pow])
    rw [mul_pow, localizedRoot_sq, hA, ← hU, ← mul_assoc, ← mul_pow,
      U.inv_mul, one_pow, one_mul]
  exact localizedRootLift b d (baseAlg a d) ((↑U⁻¹ : S a d) * localizedRoot a d)
    hs (localizedBase_isUnit a d)

private theorem scaleUp_base (a b d u : A) (h : a = u^2*b) (hd : u ∣ d) (x : A) :
    scaleUp (K := K) a b d u h hd (base b d x) = base a d x := by
  unfold scaleUp
  rw [localizedRootLift_base]
  rfl

private theorem scaleUp_root (a b d u : A) (h : a = u^2*b) (hd : u ∣ d) :
    scaleUp (K := K) a b d u h hd (localizedRoot b d) =
      (↑(boundaryUnit a d u hd)⁻¹ : S a d) * localizedRoot a d := by
  unfold scaleUp
  rw [localizedRootLift_root]

/-- The root scaling by an invertible boundary factor identifies the
two actual affine marked covers over the original coefficient field. -/
def localizedRootScale (a b d u : A) (h : a = u^2*b) (hd : u ∣ d) :
    S a d ≃ₐ[K] S b d := by
  let f := scaleDown (K := K) a b d u h
  let g := scaleUp (K := K) a b d u h hd
  let U := boundaryUnit a d u hd
  let V := boundaryUnit b d u hd
  have hU : (↑U : S a d) = base a d u := boundaryUnit_val a d u hd
  have hV : (↑V : S b d) = base b d u := boundaryUnit_val b d u hd
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply localizedRootAlgHom_ext
    · intro x
      change f (g (base b d x)) = base b d x
      rw [scaleUp_base a b d u h hd x, scaleDown_base a b d u h x]
    · change f (g (localizedRoot b d)) = localizedRoot b d
      have hMap : Units.map f.toMonoidHom U = V := by
        apply Units.ext
        change f (↑U : S a d) = (↑V : S b d)
        rw [hU, hV, scaleDown_base a b d u h u]
      have hInv : f (↑U⁻¹ : S a d) = (↑V⁻¹ : S b d) := by
        have hx := congrArg (fun W : (S b d)ˣ => (↑W⁻¹ : S b d)) hMap
        exact hx
      rw [scaleUp_root a b d u h hd, map_mul, scaleDown_root a b d u h]
      change f (↑U⁻¹ : S a d) * (base b d u * localizedRoot b d) = _
      rw [hInv, ← hV, ← mul_assoc, V.inv_mul, one_mul]
  · apply localizedRootAlgHom_ext
    · intro x
      change g (f (base a d x)) = base a d x
      rw [scaleDown_base a b d u h x, scaleUp_base a b d u h hd x]
    · change g (f (localizedRoot a d)) = localizedRoot a d
      rw [scaleDown_root a b d u h, map_mul, scaleUp_base a b d u h hd u,
        scaleUp_root a b d u h hd, ← hU, ← mul_assoc, U.mul_inv, one_mul]

#print axioms localizedRootScale

end
end Mumford.QuadraticCover
