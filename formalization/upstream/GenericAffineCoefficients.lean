import MumfordUpstream.GenericRawFormInjection
import Mathlib.Algebra.Field.Equiv

/-! The coordinate map induced by a field point with the actual generic
stalk as its residue field is the fraction map on every affine open. -/

namespace MumfordUpstream.GenericAffineCoefficients

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.AffineNativeForms MumfordUpstream.GenericRawFormInjection
open MumfordUpstream.GenericFormFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

private theorem germ_stalkCongr_inv {X : Scheme} (U : X.Opens) {x y : X}
    (h : x = y) (hx : x ∈ U) (hy : y ∈ U) :
    X.presheaf.germ U y hy ≫ (eqToIso (congrArg X.presheaf.stalk h)).inv =
      X.presheaf.germ U x hx := by
  subst y
  simp

theorem rawFormPullback_injective_at_genericAffine
    {L : Type} [Field L] [Algebra ℂ L] {Y : Over complexBase} [IsIntegral Y.left]
    (g : affineOver L ⟶ Y)
    (hη : g.left (IsLocalRing.closedPoint L) = genericPoint Y.left)
    [IsIso (Scheme.stalkClosedPointTo g.left)]
    (U : Y.left.Opens) [Nonempty U] (hU : IsAffineOpen U) (k : ℕ)
    [Module.Free Γ(Y.left, U) Ω[Γ(Y.left, U)⁄ℂ]] :
    Function.Injective ((rawFormPullback g (k : ℤ)).app (op U)) := by
  let X := Y.left
  let R := Γ(X, U)
  let D := Γ((affineOver L).left, g.left ⁻¹ᵁ U)
  let K := X.functionField
  let x := g.left (IsLocalRing.closedPoint L)
  have hηx : x = genericPoint X := hη
  have hgen : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty U))
  have hx : x ∈ U := hηx.symm ▸ hgen
  let eD : D ≅ CommRingCat.of L :=
    ((Spec (CommRingCat.of L)).presheaf.mapIso
      (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem g.left hx).symm).op) ≪≫
      Scheme.ΓSpecIso (CommRingCat.of L)
  let eK : K ≅ CommRingCat.of L :=
    (eqToIso (congrArg X.presheaf.stalk hηx)).symm ≪≫ asIso (Scheme.stalkClosedPointTo g.left)
  have hcoeff : g.left.app U ≫ eD.hom = X.germToFunctionField U ≫ eK.hom := by
    exact (Scheme.germ_stalkClosedPointTo g.left U hx).symm.trans (by
      change X.presheaf.germ U x hx ≫ Scheme.stalkClosedPointTo g.left =
        X.presheaf.germ U (genericPoint X) hgen ≫
          (eqToIso (congrArg X.presheaf.stalk hηx)).inv ≫ Scheme.stalkClosedPointTo g.left
      rw [← Category.assoc, germ_stalkCongr_inv _ hηx hx hgen])
  let hR : IsDomain R := Function.Injective.isDomain (X.germToFunctionField U).hom
    (X.germToFunctionField_injective U)
  let s := Algebraic.Sheaves.sectionPullback g U
  let : Algebra R D := s.toRingHom.toAlgebra
  let : IsFractionRing R K := functionField_isFractionRing_of_isAffineOpen X U hU
  let j := eD ≪≫ eK.symm
  let e : D ≃+* K := RingEquiv.ofBijective j.hom.hom
    ((ConcreteCategory.isIso_iff_bijective j.hom).mp inferInstance)
  have hD : IsField D := e.toMulEquiv.isField (Field.toIsField K)
  let v : D ≃ₐ[R] K :=
    { e with
      commutes' t := by
        apply ((ConcreteCategory.isIso_iff_bijective eK.hom).mp inferInstance).injective
        have he : eK.hom (e (algebraMap R D t)) = eD.hom (g.left.app U t) := by
          have hh : ((j.hom ≫ eK.hom) : D ⟶ CommRingCat.of L) = eD.hom := by
            simp [j, Category.assoc]
          exact ConcreteCategory.congr_hom hh (g.left.app U t)
        exact he.trans (ConcreteCategory.congr_hom hcoeff t) }
  have hfrac : IsFractionRing R D :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R) v.symm
  exact rawFormPullback_injective_of_fractionField g U k hD hfrac

#print axioms rawFormPullback_injective_at_genericAffine

end
end MumfordUpstream.GenericAffineCoefficients
