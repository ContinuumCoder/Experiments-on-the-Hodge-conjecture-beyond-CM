import MumfordUpstream.CyclicPeriodUnbranchedDeck
import Mathlib.RingTheory.Kaehler.Basic

/-! The first eigenform as an algebraic differential on the actual chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Polynomial Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private abbrev A := UnbranchedCoverRing b p
private abbrev B := UnbranchedBaseRing b p

private theorem unbranchedCoveringCoordinate_isUnit :
    IsUnit (unbranchedCoveringCoordinate b p) := by
  apply (isUnit_pow_iff b.coverDegree_ne_zero).mp
  have h : AdjoinRoot.mk (unbranchedEquation b p) (unbranchedEquation b p) = 0 :=
    AdjoinRoot.mk_self
  change AdjoinRoot.mk (unbranchedEquation b p)
    (X ^ b.coverDegree - C (unbranchedRadicand b p : B b p)) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_C] at h
  change (unbranchedCoveringCoordinate b p) ^ b.coverDegree -
    algebraMap (B b p) (A b p) (unbranchedRadicand b p : B b p) = 0 at h
  rw [sub_eq_zero.mp h]
  exact (unbranchedRadicand b p).isUnit.map (algebraMap (B b p) (A b p))

def unbranchedCoveringUnit : (A b p)ˣ :=
  (unbranchedCoveringCoordinate_isUnit b p).unit

@[simp] theorem unbranchedCoveringUnit_val :
    (unbranchedCoveringUnit b p : A b p) = unbranchedCoveringCoordinate b p :=
  (unbranchedCoveringCoordinate_isUnit b p).unit_spec

def unbranchedParameterCoordinate : A b p :=
  algebraMap (B b p) (A b p) (algebraMap ℂ[X] (B b p) X)

/-- This is (dt/y) in the module of algebraic differentials of the
unbranched chart over the complex numbers. -/
def unbranchedFirstEigenform : KaehlerDifferential ℂ (A b p) :=
  (↑(unbranchedCoveringUnit b p)⁻¹ : A b p) •
    KaehlerDifferential.D ℂ (A b p) (unbranchedParameterCoordinate b p)

private theorem unbranchedDeck_coveringUnit_inv (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    unbranchedDeck b p ζ hζ (↑(unbranchedCoveringUnit b p)⁻¹ : A b p) =
      algebraMap ℂ (A b p) ζ⁻¹ * (↑(unbranchedCoveringUnit b p)⁻¹ : A b p) := by
  have hζ₀ : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow b.coverDegree_ne_zero] at hζ
    exact zero_ne_one hζ
  let f := (unbranchedDeck b p ζ hζ).toMonoidHom
  let z := Units.mk0 ζ hζ₀
  have h : Units.map f (unbranchedCoveringUnit b p) =
      Units.map (algebraMap ℂ (A b p)).toMonoidHom z * unbranchedCoveringUnit b p := by
    apply Units.ext
    change unbranchedDeck b p ζ hζ (unbranchedCoveringUnit b p : A b p) =
      algebraMap ℂ (A b p) ζ * (unbranchedCoveringUnit b p : A b p)
    simpa only [unbranchedCoveringUnit_val] using unbranchedDeck_root b p ζ hζ
  have hi := congrArg (fun u : (A b p)ˣ => ((u⁻¹ : (A b p)ˣ) : A b p)) h
  simpa [f, z, mul_comm] using hi

private def pullbackDifferential {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (x : KaehlerDifferential ℂ S) :
    KaehlerDifferential ℂ T := by
  letI : Algebra S T := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact KaehlerDifferential.map ℂ ℂ S T x

private theorem pullbackDifferential_smul_D {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (a t : S) :
    pullbackDifferential f (a • KaehlerDifferential.D ℂ S t) =
      f a • KaehlerDifferential.D ℂ T (f t) := by
  letI : Algebra S T := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  change KaehlerDifferential.map ℂ ℂ S T (a • KaehlerDifferential.D ℂ S t) = _
  rw [map_smul, KaehlerDifferential.map_D]
  rfl

def unbranchedDeckOnDifferentials (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    KaehlerDifferential ℂ (A b p) → KaehlerDifferential ℂ (A b p) :=
  pullbackDifferential ((unbranchedDeck b p ζ hζ).restrictScalars ℂ)

/-- Pullback on the actual differential module sends the first eigenform
to inverse scalar times itself. -/
theorem unbranchedDeckOnDifferentials_firstEigenform (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    unbranchedDeckOnDifferentials b p ζ hζ (unbranchedFirstEigenform b p) =
      ζ⁻¹ • unbranchedFirstEigenform b p := by
  rw [unbranchedDeckOnDifferentials, unbranchedFirstEigenform, pullbackDifferential_smul_D]
  change unbranchedDeck b p ζ hζ (↑(unbranchedCoveringUnit b p)⁻¹ : A b p) •
    KaehlerDifferential.D ℂ (A b p) (unbranchedDeck b p ζ hζ (unbranchedParameterCoordinate b p)) =
    ζ⁻¹ • ((↑(unbranchedCoveringUnit b p)⁻¹ : A b p) •
      KaehlerDifferential.D ℂ (A b p) (unbranchedParameterCoordinate b p))
  have ht : unbranchedDeck b p ζ hζ (unbranchedParameterCoordinate b p) =
      unbranchedParameterCoordinate b p :=
    (unbranchedDeck b p ζ hζ).commutes _
  rw [ht, unbranchedDeck_coveringUnit_inv, mul_smul, IsScalarTower.algebraMap_smul]

#print axioms unbranchedDeckOnDifferentials_firstEigenform

end

end MumfordUpstream.CyclicPeriodCompactCurve
