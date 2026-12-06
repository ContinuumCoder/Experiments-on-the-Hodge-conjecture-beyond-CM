import MumfordUpstream.GaussianEllipticGlobalForm

/-! Both actual elliptic chart differentials generate their cotangent lines. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem kaehlerChartPullback_bijective {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) :
    Function.Bijective (kaehlerChartPullback e.toAlgHom) := by
  have h₁ : Function.LeftInverse (kaehlerChartPullback e.symm.toAlgHom)
      (kaehlerChartPullback e.toAlgHom) := by
    intro x
    rw [← kaehlerChartPullback_comp,AlgEquiv.symm_comp]
    exact kaehlerChartPullback_id x
  have h₂ : Function.RightInverse (kaehlerChartPullback e.symm.toAlgHom)
      (kaehlerChartPullback e.toAlgHom) := by
    intro x
    rw [← kaehlerChartPullback_comp,AlgEquiv.comp_symm]
    exact kaehlerChartPullback_id x
  exact ⟨h₁.injective,h₂.surjective⟩

/-- Transport a free rank-one cotangent module through a change of affine coordinates. -/
def kaehlerChartTransportRankOne {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (g : A ≃ₗ[A] Ω[A⁄ℂ]) : B ≃ₗ[B] Ω[B⁄ℂ] := by
  let f : B →ₗ[B] Ω[B⁄ℂ] :=
    { toFun := fun x => kaehlerChartPullback e.toAlgHom (g (e.symm x))
      map_add' := fun x y => by simp [kaehlerChartPullback]
      map_smul' := fun a x => by
        rw [smul_eq_mul,map_mul,← smul_eq_mul,map_smul,kaehlerChartPullback_smul]
        change e (e.symm a) • _ = a • _
        rw [AlgEquiv.apply_symm_apply] }
  exact LinearEquiv.ofBijective f
    ((kaehlerChartPullback_bijective e).comp (g.bijective.comp e.symm.bijective))

theorem kaehlerChartTransportRankOne_apply {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (g : A ≃ₗ[A] Ω[A⁄ℂ]) (x : B) :
    kaehlerChartTransportRankOne e g x = kaehlerChartPullback e.toAlgHom (g (e.symm x)) := rfl

def kaehlerChartNegatedRankOne {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (g : A ≃ₗ[A] Ω[A⁄ℂ]) :
    B ≃ₗ[B] Ω[B⁄ℂ] :=
  (kaehlerChartTransportRankOne e g).trans (LinearEquiv.neg B)

theorem kaehlerChartNegatedRankOne_apply {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (g : A ≃ₗ[A] Ω[A⁄ℂ]) (z : B) :
    kaehlerChartNegatedRankOne e g z = -kaehlerChartPullback e.toAlgHom (g (e.symm z)) := rfl

theorem kaehlerChartNegatedRankOne_one {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (g : A ≃ₗ[A] Ω[A⁄ℂ])
    (ω : Ω[A⁄ℂ]) (h : g 1 = ω) :
    kaehlerChartNegatedRankOne e g 1 = -kaehlerChartPullback e.toAlgHom ω := by
  rw [kaehlerChartNegatedRankOne_apply, map_one, h]

end

end MumfordUpstream.CyclicPeriodCompactCurve

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Module MumfordUpstream.CyclicPeriodCompactCurve
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
private def ellipticReciprocalDifferentialEquiv :=
  kaehlerChartNegatedRankOne ellipticReciprocalChartEquiv ellipticAffineDifferentialBasis

set_option maxHeartbeats 2000000 in
def ellipticChartDifferentialEquiv : (i : Bool) →
    ellipticChartRing i ≃ₗ[ellipticChartRing i] Ω[ellipticChartRing i⁄ℂ]
  | false => ellipticAffineDifferentialBasis
  | true => ellipticReciprocalDifferentialEquiv

set_option maxHeartbeats 2000000 in
theorem ellipticChartDifferentialEquiv_one (i : Bool) :
    ellipticChartDifferentialEquiv i 1 = ellipticChartDifferential i := by
  have h₁ : ellipticAffineDifferentialBasis 1 = ellipticAffineDifferential := by
    change (1 : AffineRing .E₀) • ellipticAffineDifferential = _
    exact one_smul _ _
  cases i
  · exact h₁
  · exact kaehlerChartNegatedRankOne_one ellipticReciprocalChartEquiv
      ellipticAffineDifferentialBasis ellipticAffineDifferential h₁

/-- The actual Weierstrass form is a basis on both affine charts. -/
def ellipticChartDifferentialBasis (i : Bool) :
    Basis (Fin 1) (ellipticChartRing i) Ω[ellipticChartRing i⁄ℂ] :=
  (Basis.singleton (Fin 1) (ellipticChartRing i)).map (ellipticChartDifferentialEquiv i)

theorem ellipticChartDifferentialBasis_apply (i : Bool) (j : Fin 1) :
    ellipticChartDifferentialBasis i j = ellipticChartDifferential i := by
  rw [ellipticChartDifferentialBasis,Basis.map_apply,Basis.singleton_apply,
    ellipticChartDifferentialEquiv_one]

#print axioms ellipticChartDifferentialBasis_apply

end

end MumfordUpstream.GaussianAuxiliaryCurves
