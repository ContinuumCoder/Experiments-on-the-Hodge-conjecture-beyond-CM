import OAI.AlgebraicGeometry.SheafCohomology.Projective.NegativeLaurentVanishing
import OAI.AlgebraicGeometry.SheafCohomology.Projective.LaurentZeroNegative
import OAI.AlgebraicGeometry.SheafCohomology.Projective.BaseCechAllDegrees
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleFinitePresentation

/-! The negative twists on the coordinate cover of each affine-base
projective-space chart in the compact cubic ambient bundle. -/

namespace MumfordUpstream.CubicAmbientTwistCech

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open OAI.AlgebraicGeometry.SheafCohomology
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev ambientTwistCech (R : Type) [CommRing R] (j : Fin 5) (d : ℤ) :=
  OrderedBaseCech.Scheme.Modules.orderedBaseCechComplex
    (MvPolynomialClosure.MvPolynomial.homogeneousProjπ (R := R) (σ := Fin 5))
    (TwistPowers.MvPolynomial.coordinateHyperplaneTwist (R := R) j d)
    (StandardCech.MvPolynomial.coordinateOpenCover (R := R) (σ := Fin 5))

/-- For the actual coordinate twists on relative projective four-space
over an affine base, the ordered Čech cohomology of a negative twist
vanishes in all degrees below four. -/
theorem ambientNegativeTwistCech_isZero (R : Type) [CommRing R] (j : Fin 5)
    (d : ℤ) (hd : d < 0) (q : ℕ) (hq : q < 4) :
    IsZero ((ambientTwistCech R j d).homology q) := by
  let L := TwistCechWeights.MvPolynomial.coordinateHomogeneousLaurentOrderedCechComplex (R := R) j d
  let e := TwistCech.MvPolynomial.coordinateHyperplaneTwistOrderedBaseCechComplexIso (R := R) j d ≪≫
    TwistCechWeights.MvPolynomial.coordinateHomogeneousLaurentOrderedCechComplexIso (R := R) j d
  have hL : Subsingleton (L.homology q) := by
    cases q with
    | zero => exact LaurentZeroNegative.MvPolynomial.homogeneousLaurentHZero_subsingleton_of_neg (R := R) j d hd
    | succ q =>
      apply NegativeLaurentVanishing.MvPolynomial.coordinateHomogeneousLaurentPositiveHomology_subsingleton_of_card_ne
        (R := R) j d q
      rw [Fintype.card_fin]
      omega
  have hZ : IsZero (L.homology q) := ModuleCat.isZero_iff_subsingleton.mpr hL
  exact hZ.of_iso ((HomologicalComplex.homologyFunctor _ (.up ℕ) q).mapIso e)

/-- The affine-cover computation also gives derived sheaf cohomology in the
same range, including for twists of degree at most minus five. -/
theorem relativeNegativeTwist_cohomology_subsingleton (R : Type) [CommRing R] (j : Fin 5)
    (d : ℤ) (hd : d < 0) (q : ℕ) (hq : q < 4) :
    Subsingleton (AffineH.Projective.H (TwistPowers.MvPolynomial.coordinateHyperplaneTwist (R := R) j d) q) := by
  let M := TwistPowers.MvPolynomial.coordinateHyperplaneTwist (R := R) j d
  let π := MvPolynomialClosure.MvPolynomial.homogeneousProjπ (R := R) (σ := Fin 5)
  let U := StandardCech.MvPolynomial.coordinateOpenCover (R := R) (σ := Fin 5)
  let : M.IsQuasicoherent := InvertibleFinitePresentation.invertible_quasicoherent
    (TwistPowers.MvPolynomial.coordinateHyperplaneTwist_isInvertible (R := R) j d)
  let e := BaseCechAllDegrees.orderedBaseCechHomologyAffineHLinearEquiv π M U
    (TopologicalSpace.IsOpenCover.mk
      (StandardCech.MvPolynomial.iSup_coordinateOpenCover_eq_top (R := R) (σ := Fin 5)))
    (StandardCech.MvPolynomial.coordinateOpenCover_isAffineOpen (R := R)) q
  have h := ModuleCat.isZero_iff_subsingleton.mp (ambientNegativeTwistCech_isZero R j d hd q hq)
  exact ⟨fun a b => e.symm.injective (@Subsingleton.elim _ h _ _)⟩

#print axioms ambientNegativeTwistCech_isZero
#print axioms relativeNegativeTwist_cohomology_subsingleton

end
end MumfordUpstream.CubicAmbientTwistCech
