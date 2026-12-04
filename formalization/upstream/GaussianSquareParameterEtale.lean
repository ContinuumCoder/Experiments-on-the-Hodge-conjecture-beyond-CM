import MumfordUpstream.GaussianAlgebraicCubicFamily

/-! The native change of auxiliary parameter is étale on the nonzero
root line. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Polynomial
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme

noncomputable section

set_option maxHeartbeats 450000

private abbrev A := ParameterUnitRing
private abbrev L := PuncturedSquareRootRing
private abbrev r := AdjoinRoot.root puncturedSquareRootPolynomial

private def cUnit : Aˣ := (IsLocalization.Away.algebraMap_isUnit (S := A) (X : ℂ[X])).unit

private theorem cUnit_val : (cUnit : A) = puncturedParameterCoordinate :=
  (IsLocalization.Away.algebraMap_isUnit (S := A) (X : ℂ[X])).unit_spec

private theorem puncturedRoot_etale_alg : Algebra.Etale A L := by
  have h : (X : A[X]) ^ 2 - C (cUnit : A) = puncturedSquareRootPolynomial :=
    congrArg (fun c : A => X ^ 2 - C c) cUnit_val
  exact Eq.mp (congrArg (fun f : A[X] => Algebra.Etale A (AdjoinRoot f)) h)
    (quadraticUnitAdjoinRoot_etale cUnit)

private abbrev base : A →ₐ[ℂ] L := (Algebra.algHom A A L).restrictScalars ℂ

private theorem root_sq : r ^ 2 = base puncturedParameterCoordinate := by
  have h : AdjoinRoot.mk puncturedSquareRootPolynomial (X ^ 2 - C puncturedParameterCoordinate) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

private def rootUnit : Lˣ := ((isUnit_pow_iff two_ne_zero).mp (by
  rw [root_sq]
  exact (cUnit_val ▸ cUnit.isUnit).map base)).unit

private theorem rootUnit_val : (rootUnit : L) = r := IsUnit.unit_spec _

private theorem unitParameterAlgHom_coordinate {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ) :
    unitParameterAlgHom u puncturedParameterCoordinate = u := by
  change unitParameterAlgHom u (algebraMap ℂ[X] A X) = (u : B)
  unfold unitParameterAlgHom
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact Polynomial.aeval_X _

private theorem parameterHom_ext {B : Type} [CommRing B] [Algebra ℂ B] {f g : A →ₐ[ℂ] B}
    (h : f puncturedParameterCoordinate = g puncturedParameterCoordinate) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : ℂ[X]))
  let i := Algebra.algHom ℂ ℂ[X] A
  have h' : f.comp i = g.comp i := Polynomial.algHom_ext h
  change (f.comp i).toRingHom = (g.comp i).toRingHom
  exact congrArg (fun a : ℂ[X] →ₐ[ℂ] B => a.toRingHom) h'

private def squareEndomorphism : A →ₐ[ℂ] A := unitParameterAlgHom (cUnit ^ 2)

private def toRoot : A →ₐ[ℂ] L := unitParameterAlgHom rootUnit

private def fromRoot : L →ₐ[ℂ] A :=
  AdjoinRoot.liftAlgHom puncturedSquareRootPolynomial squareEndomorphism puncturedParameterCoordinate (by
    change (X ^ 2 - C puncturedParameterCoordinate).eval₂ squareEndomorphism.toRingHom
      puncturedParameterCoordinate = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change puncturedParameterCoordinate ^ 2 - squareEndomorphism puncturedParameterCoordinate = 0
    rw [squareEndomorphism, unitParameterAlgHom_coordinate, Units.val_pow_eq_pow_val, cUnit_val, sub_self])

private theorem toRoot_square : toRoot.comp squareEndomorphism = base := by
  apply parameterHom_ext
  simp only [AlgHom.comp_apply, squareEndomorphism, unitParameterAlgHom_coordinate,
    Units.val_pow_eq_pow_val, cUnit_val, map_pow, toRoot, rootUnit_val]
  exact root_sq

private theorem fromRoot_base (a : A) : fromRoot (base a) = squareEndomorphism a := by
  change fromRoot (AdjoinRoot.of puncturedSquareRootPolynomial a) = _
  simp [fromRoot]

private theorem fromRoot_root : fromRoot r = puncturedParameterCoordinate := by simp [fromRoot]

private theorem fromRoot_toRoot : fromRoot.comp toRoot = AlgHom.id ℂ A := by
  apply parameterHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply, toRoot, unitParameterAlgHom_coordinate,
    rootUnit_val, fromRoot_root]

private theorem toRoot_fromRoot : toRoot.comp fromRoot = AlgHom.id ℂ L := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change toRoot (fromRoot (base a)) = base a
    rw [fromRoot_base]
    exact DFunLike.congr_fun toRoot_square a
  · change toRoot (fromRoot r) = r
    rw [fromRoot_root, toRoot, unitParameterAlgHom_coordinate, rootUnit_val]

/-- The chosen root is an invertible coordinate on the auxiliary root line. -/
def puncturedRootParameterEquiv : A ≃ₐ[ℂ] L :=
  AlgEquiv.ofAlgHom toRoot fromRoot toRoot_fromRoot fromRoot_toRoot

theorem puncturedRootCharacter_ext {B : Type} [CommRing B] [Algebra ℂ B] {f g : L →ₐ[ℂ] B}
    (h : f r = g r) : f = g := by
  have h' : f.comp toRoot = g.comp toRoot := by
    apply parameterHom_ext
    simpa only [AlgHom.comp_apply, toRoot, unitParameterAlgHom_coordinate, rootUnit_val] using h
  apply AlgHom.ext
  intro z
  obtain ⟨u, rfl⟩ := puncturedRootParameterEquiv.surjective z
  exact DFunLike.congr_fun h' u

theorem puncturedRootCharacter_ne_zero (f : L →ₐ[ℂ] ℂ) : f r ≠ 0 := by
  have h := rootUnit.isUnit.map f
  rw [rootUnit_val] at h
  exact h.ne_zero

theorem puncturedRoot_pow_four : r ^ 4 = (base puncturedParameterCoordinate) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, root_sq]

private theorem squareEndomorphism_etale : squareEndomorphism.toRingHom.Etale := by
  have hB : base.toRingHom.Etale := by
    change (algebraMap A L).Etale
    exact (RingHom.etale_algebraMap (R := A) (S := L)).mpr puncturedRoot_etale_alg
  have hInv : fromRoot.toRingHom.Etale := by
    apply RingHom.Etale.of_bijective
    exact ⟨(show Function.LeftInverse toRoot fromRoot from
      fun a => DFunLike.congr_fun toRoot_fromRoot a).injective,
      (show Function.RightInverse toRoot fromRoot from
        fun a => DFunLike.congr_fun fromRoot_toRoot a).surjective⟩
  have h : fromRoot.toRingHom.comp base.toRingHom = squareEndomorphism.toRingHom :=
    RingHom.ext fromRoot_base
  exact h ▸ RingHom.Etale.stableUnderComposition _ _ hB hInv

/-- The actual map to the affine cubic parameter line, given by
\(\lambda=r^4\), is étale. -/
theorem squareRootParameterToCubic_etale : Etale squareRootParameterToCubic := by
  have h₁ : (algebraMap A L).Etale := (RingHom.etale_algebraMap (R := A) (S := L)).mpr puncturedRoot_etale_alg
  let f : CommRingCat.of ℂ[X] ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap ℂ[X] A)
  let : IsOpenImmersion (Spec.map f) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of ℂ[X]) (X : ℂ[X])
  have h₂ : (algebraMap ℂ[X] A).Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := f)).mp (inferInstanceAs (Etale (Spec.map f)))
  have h₃ := RingHom.Etale.stableUnderComposition _ _ h₂ squareEndomorphism_etale
  have hcomp : squareEndomorphism.comp (Algebra.algHom ℂ ℂ[X] A) =
      (Polynomial.aeval (puncturedParameterCoordinate ^ 2) : ℂ[X] →ₐ[ℂ] A) := by
    apply Polynomial.algHom_ext
    change squareEndomorphism puncturedParameterCoordinate = _
    rw [squareEndomorphism, unitParameterAlgHom_coordinate, Units.val_pow_eq_pow_val,
      cUnit_val, Polynomial.aeval_X]
  have h₄ : ((Polynomial.aeval (puncturedParameterCoordinate ^ 2) : ℂ[X] →ₐ[ℂ] A).toRingHom).Etale :=
    (congrArg AlgHom.toRingHom hcomp) ▸ h₃
  let : Etale (Spec.map (CommRingCat.ofHom (algebraMap A L))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h₁
  let : Etale (Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (puncturedParameterCoordinate ^ 2) : ℂ[X] →ₐ[ℂ] A).toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h₄
  change Etale (Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (puncturedParameterCoordinate ^ 2) : ℂ[X] →ₐ[ℂ] A).toRingHom))
  infer_instance

#print axioms squareRootParameterToCubic_etale

end

end MumfordUpstream.GaussianCompactCubicChart
