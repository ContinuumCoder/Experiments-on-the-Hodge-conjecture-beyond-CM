import Mumford.QuadraticCoverEtale

/-! The universal property of the affine open of a quadratic cover
obtained by inverting a base function. -/

namespace Mumford.QuadraticCover

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

abbrev localizedDenominator (a d : A) : RootAlgebra a := algebraMap A (RootAlgebra a) d

abbrev LocalizedRootAlgebra (a d : A) := Localization.Away (localizedDenominator a d)

abbrev localizedRoot (a d : A) : LocalizedRootAlgebra a d :=
  algebraMap (RootAlgebra a) _ (rootCoordinate a)

theorem localizedRoot_sq (a d : A) :
    localizedRoot a d ^ 2 = algebraMap A (LocalizedRootAlgebra a d) a := by
  let f := algebraMap (RootAlgebra a) (LocalizedRootAlgebra a d)
  calc
    _ = f (rootCoordinate a ^ 2) := (map_pow f _ _).symm
    _ = f (algebraMap A (RootAlgebra a) a) := congrArg f (rootCoordinate_sq a)
    _ = _ := (IsScalarTower.algebraMap_apply A (RootAlgebra a) (LocalizedRootAlgebra a d) a).symm

theorem localizedBase_isUnit (a d : A) : IsUnit (algebraMap A (LocalizedRootAlgebra a d) d) := by
  rw [IsScalarTower.algebraMap_apply A (RootAlgebra a)]
  exact IsLocalization.Away.algebraMap_isUnit (S := LocalizedRootAlgebra a d) (localizedDenominator a d)

variable {S : Type} [CommRing S] [Algebra K S]

private def quadrLift (a : A) (φ : A →ₐ[K] S) (w : S) (hw : w ^ 2 = φ a) :
    RootAlgebra a →ₐ[K] S :=
  AdjoinRoot.liftAlgHom (rootEquation a) φ w (by
    simp only [rootEquation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C,sub_eq_zero]
    exact hw)

private theorem quadrLift_base (a : A) (φ : A →ₐ[K] S) (w : S) (hw : w ^ 2 = φ a) (x : A) :
    quadrLift a φ w hw (algebraMap A (RootAlgebra a) x) = φ x :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

def localizedRootLift (a d : A) (φ : A →ₐ[K] S) (w : S)
    (hw : w ^ 2 = φ a) (hd : IsUnit (φ d)) : LocalizedRootAlgebra a d →ₐ[K] S :=
  IsLocalization.Away.liftAlgHom (localizedDenominator a d) (by
    exact (quadrLift_base a φ w hw d).symm ▸ hd)

private theorem localizedRootLift_on_rootAlgebra (a d : A) (φ : A →ₐ[K] S) (w : S)
    (hw : w ^ 2 = φ a) (hd : IsUnit (φ d)) (x : RootAlgebra a) :
    localizedRootLift a d φ w hw hd (algebraMap (RootAlgebra a) _ x) = quadrLift a φ w hw x := by
  unfold localizedRootLift
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem localizedRootLift_base (a d : A) (φ : A →ₐ[K] S) (w : S)
    (hw : w ^ 2 = φ a) (hd : IsUnit (φ d)) (x : A) :
    localizedRootLift a d φ w hw hd (algebraMap A _ x) = φ x := by
  rw [IsScalarTower.algebraMap_apply A (RootAlgebra a),localizedRootLift_on_rootAlgebra,quadrLift_base]

theorem localizedRootLift_root (a d : A) (φ : A →ₐ[K] S) (w : S)
    (hw : w ^ 2 = φ a) (hd : IsUnit (φ d)) :
    localizedRootLift a d φ w hw hd (localizedRoot a d) = w := by
  rw [localizedRoot,localizedRootLift_on_rootAlgebra]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem localizedRootAlgHom_ext {a d : A} {f g : LocalizedRootAlgebra a d →ₐ[K] S}
    (hBase : ∀ x : A, f (algebraMap A _ x) = g (algebraMap A _ x))
    (hRoot : f (localizedRoot a d) = g (localizedRoot a d)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (localizedDenominator a d))
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro x
    exact hBase x
  · exact hRoot

section Congruence

private def localizedRootMap (e : A →ₐ[K] S) (a d : A) :
    LocalizedRootAlgebra a d →ₐ[K] LocalizedRootAlgebra (e a) (e d) :=
  localizedRootLift a d ((Algebra.algHom K S _).comp e) (localizedRoot (e a) (e d))
    (localizedRoot_sq (e a) (e d)) (localizedBase_isUnit (e a) (e d))

private theorem localizedRootMap_base (e : A →ₐ[K] S) (a d x : A) :
    localizedRootMap e a d (algebraMap A _ x) = algebraMap S _ (e x) :=
  localizedRootLift_base a d ((Algebra.algHom K S _).comp e) _
    (localizedRoot_sq (e a) (e d)) (localizedBase_isUnit (e a) (e d)) x

private theorem localizedRootMap_root (e : A →ₐ[K] S) (a d : A) :
    localizedRootMap e a d (localizedRoot a d) = localizedRoot (e a) (e d) :=
  localizedRootLift_root a d ((Algebra.algHom K S _).comp e) _
    (localizedRoot_sq (e a) (e d)) (localizedBase_isUnit (e a) (e d))

private def localizedRootMapInv (e : A ≃ₐ[K] S) (a d : A) :
    LocalizedRootAlgebra (e a) (e d) →ₐ[K] LocalizedRootAlgebra a d := by
  let f : S →ₐ[K] LocalizedRootAlgebra a d := (Algebra.algHom K A _).comp e.symm.toAlgHom
  refine localizedRootLift (e a) (e d) f (localizedRoot a d) ?_ ?_
  · change localizedRoot a d ^ 2 = algebraMap A _ (e.symm (e a))
    rw [e.symm_apply_apply,localizedRoot_sq]
  · change IsUnit (algebraMap A (LocalizedRootAlgebra a d) (e.symm (e d)))
    rw [e.symm_apply_apply]
    exact localizedBase_isUnit a d

private theorem localizedRootMapInv_base (e : A ≃ₐ[K] S) (a d : A) (x : S) :
    localizedRootMapInv e a d (algebraMap S _ x) = algebraMap A _ (e.symm x) := by
  unfold localizedRootMapInv
  rw [localizedRootLift_base]
  rfl

private theorem localizedRootMapInv_root (e : A ≃ₐ[K] S) (a d : A) :
    localizedRootMapInv e a d (localizedRoot (e a) (e d)) = localizedRoot a d := by
  unfold localizedRootMapInv
  rw [localizedRootLift_root]

/-- A change of coordinates in the base ring transports the quadratic
algebra together with its prescribed principal open. -/
def localizedRootCongr (e : A ≃ₐ[K] S) (a d : A) :
    LocalizedRootAlgebra a d ≃ₐ[K] LocalizedRootAlgebra (e a) (e d) := by
  refine AlgEquiv.ofAlgHom (localizedRootMap e.toAlgHom a d) (localizedRootMapInv e a d) ?_ ?_
  · apply localizedRootAlgHom_ext
    · intro x
      change localizedRootMap e.toAlgHom a d (localizedRootMapInv e a d (algebraMap S _ x)) = _
      rw [localizedRootMapInv_base,localizedRootMap_base]
      exact congrArg (algebraMap S _) (e.apply_symm_apply x)
    · change localizedRootMap e.toAlgHom a d (localizedRootMapInv e a d (localizedRoot (e a) (e d))) = _
      rw [localizedRootMapInv_root,localizedRootMap_root]
      rfl
  · apply localizedRootAlgHom_ext
    · intro x
      change localizedRootMapInv e a d (localizedRootMap e.toAlgHom a d (algebraMap A _ x)) = _
      rw [localizedRootMap_base]
      change localizedRootMapInv e a d (algebraMap S (LocalizedRootAlgebra (e a) (e d)) (e x)) = _
      rw [localizedRootMapInv_base]
      exact congrArg (algebraMap A _) (e.symm_apply_apply x)
    · change localizedRootMapInv e a d (localizedRootMap e.toAlgHom a d (localizedRoot a d)) = _
      rw [localizedRootMap_root]
      exact localizedRootMapInv_root e a d

theorem localizedRootCongr_base (e : A ≃ₐ[K] S) (a d x : A) :
    localizedRootCongr e a d (algebraMap A _ x) = algebraMap S _ (e x) :=
  localizedRootMap_base e.toAlgHom a d x

end Congruence

#print axioms localizedRootLift_root
#print axioms localizedRootAlgHom_ext
#print axioms localizedRootCongr_base

end
end Mumford.QuadraticCover
