import MumfordUpstream.AlgebraicAffineResidueSheafExactness
import MumfordUpstream.AlgebraicAffineCrossingDescent

/-! Change the affine boundary equation by a unit, keeping the same
strict divisor and actual residue modules. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι]
variable (c : AffineCrossingData A ι) (v : Aˣ)

/-- A unit change in the boundary equation preserves affine crossing data. -/
def changeBoundaryUnit : AffineCrossingData A ι := by
  let t := (v : A) * c.t
  have hI : Ideal.span ({c.t} : Set A) = Ideal.span {t} := by
    symm
    exact Ideal.span_singleton_mul_left_unit v.isUnit c.t
  let e : hypersurfaceRing c.t ≃ₐ[A] hypersurfaceRing t := Ideal.quotientEquivAlgOfEq A hI
  let u : c.Sˣ := Units.map (algebraMap A c.S).toMonoidHom v
  have ht : algebraMap A c.S t = (u : c.S) * c.tStrict := map_mul (algebraMap A c.S) _ _
  refine {
    g := c.g
    t := t
    normalIndex := c.normalIndex
    frame := c.frame
    normalDerivative := c.normalDerivative
    normalRegular := c.normalRegular
    boundaryRegular := v.isUnit.isRegular.mul c.boundaryRegular
    boundaryRegularOnStrict := ht.symm ▸ u.isUnit.isRegular.mul c.boundaryRegularOnStrict
    normalRegularOnBoundary := ?_
    numeratorLift := ?_
    tangentFrame := c.tangentFrame }
  · rw [← e.commutes c.g]
    exact OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      e.toRingEquiv _ c.normalRegularOnBoundary
  · intro q z
    have hL : logNumeratorLattice (K := ℂ) q (algebraMap A c.S t) = logNumeratorLattice q c.tStrict := by
      rw [ht, logNumeratorLattice_mul_unit]
    obtain ⟨w, hw⟩ := c.numeratorLift q ⟨z.val,hL ▸ z.property⟩
    have hn : w.val ∈ logNumeratorLattice (K := ℂ) q t := by
      dsimp only [t]
      rw [logNumeratorLattice_mul_unit]
      exact w.property
    have hVal := congrArg (fun y : logNumeratorLattice (K := ℂ) q c.tStrict => y.val) hw
    exact ⟨⟨w.val,hn⟩,Subtype.ext hVal⟩

theorem changeBoundaryUnit_shortExact [LinearOrder ι] (q : ℕ) :
    ((c.changeBoundaryUnit v).logResidueShortComplex q).ShortExact :=
  (c.changeBoundaryUnit v).logResidueShortComplex_shortExact q

/-- Pullback to a principal open that inverts the factor omitted from
the boundary at the marked point. -/
def invertBoundaryFactor (r : A) : AffineCrossingData (Localization.Away r) ι := by
  let T := Localization.Away r
  let : Algebra.Etale A T := Algebra.Etale.of_isLocalizationAway r
  exact (c.etaleBaseChange (B := T)).changeBoundaryUnit (IsLocalization.Away.algebraMap_isUnit r).unit

theorem invertBoundaryFactor_strict (r : A) :
    (c.invertBoundaryFactor r).g = algebraMap A (Localization.Away r) c.g := rfl

theorem invertBoundaryFactor_boundary (r : A) :
    (c.invertBoundaryFactor r).t = algebraMap A (Localization.Away r) (r*c.t) := by
  change (↑(IsLocalization.Away.algebraMap_isUnit r (S := Localization.Away r)).unit : Localization.Away r) *
    algebraMap A (Localization.Away r) c.t = _
  rw [IsUnit.unit_spec, map_mul]

#print axioms changeBoundaryUnit_shortExact
#print axioms invertBoundaryFactor_boundary

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData
