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

end

end MumfordUpstream.CyclicPeriodCompactCurve

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Module MumfordUpstream.CyclicPeriodCompactCurve
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false

def ellipticChartDifferentialEquiv (i : Bool) : ellipticChartRing i ≃ₗ[ellipticChartRing i]
    Ω[ellipticChartRing i⁄ℂ] := by
  cases i
  · exact ellipticAffineDifferentialBasis
  · let B := AuxiliaryReciprocalRing .E₀
    change B ≃ₗ[B] Ω[B⁄ℂ]
    let d := kaehlerChartTransportRankOne ellipticReciprocalChartEquiv ellipticAffineDifferentialBasis
    exact d.trans (LinearEquiv.neg B : Ω[B⁄ℂ] ≃ₗ[B] Ω[B⁄ℂ])

theorem ellipticChartDifferentialEquiv_one (i : Bool) :
    ellipticChartDifferentialEquiv i 1 = ellipticChartDifferential i := by
  have h₁ : ellipticAffineDifferentialBasis 1 = ellipticAffineDifferential := by
    change (1 : AffineRing .E₀) • ellipticAffineDifferential = _
    exact one_smul _ _
  cases i
  · exact h₁
  · change -(kaehlerChartTransportRankOne ellipticReciprocalChartEquiv ellipticAffineDifferentialBasis 1) =
      (-1 : AuxiliaryReciprocalRing .E₀) • kaehlerChartPullback
        ellipticReciprocalChartEquiv.toAlgHom ellipticAffineDifferential
    rw [kaehlerChartTransportRankOne_apply,map_one,h₁]
    let ω : Ω[AuxiliaryReciprocalRing .E₀⁄ℂ] :=
      kaehlerChartPullback ellipticReciprocalChartEquiv.toAlgHom ellipticAffineDifferential
    exact (neg_one_smul (AuxiliaryReciprocalRing .E₀) ω).symm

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
