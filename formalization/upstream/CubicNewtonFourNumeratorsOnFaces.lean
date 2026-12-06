import MumfordUpstream.CubicNewtonCartierCoefficientGluing
import MumfordUpstream.CubicNewtonCoefficientFaceGenerators

/-! The five degree-four coefficients describe actual native log
numerators on all affine faces, compatibly with restriction. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance newtonFourFaceComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

private abbrev L := Forms (CommAlgCat.of ℂ LaurentRing) 4

/-- The Laurent realization of the five coefficient sections. -/
def fourCoefficientCommonAddHom (S : NewtonFace) : faceFourCoefficientSections S →+ L where
  toFun := faceFourCoefficientToCommonForm S
  map_zero' := by
    simp [faceFourCoefficientToCommonForm, intrinsicLaurentFour, faceFourLaurent]
  map_add' x y := by
    simp only [faceFourCoefficientToCommonForm, intrinsicLaurentFour, faceFourLaurent,
      Pi.add_apply, map_add, AddMonoidAlgebra.ofCoeff_add, add_mul, add_smul, Finset.sum_add_distrib]

private def fourFractionAddHom (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    logNumeratorLattice (K := ℂ) 4 (newtonExceptionalSection S a ha) →+ L where
  toFun := newtonExceptionalLogFraction 4 S a ha
  map_zero' := by
    have h := newtonExceptionalLogFraction_smul 4 S a ha 0 0
    simpa only [zero_smul, map_zero] using h
  map_add' := newtonExceptionalLogFraction_add 4 S a ha

/-- Every degree-four coefficient section on a Newton face has a
unique native numerator with its specified Laurent realization. -/
theorem existsUnique_newtonFourNumerator_on_face (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (x : faceFourCoefficientSections S) :
    ∃! w : logNumeratorLattice (K := ℂ) 4 (newtonExceptionalSection S a ha),
      newtonExceptionalLogFraction 4 S a ha w = faceFourCoefficientToCommonForm S x := by
  classical
  let T := maximalFace a
  let z (i : Fin 5) := coefficientFaceGenerator (zeroPoleHeight (fourHeightIndex i)) T a le_rfl
  let g (i : Fin 5) : faceFourCoefficientSections T := Pi.single i (z i)
  choose r hr using fun i => exists_coefficientFace_smul_chartGenerator
    (zeroPoleHeight (fourHeightIndex i)) S a ha (x i)
  let p (i : Fin 5) := fourCoefficientSectionLinearEquivBoundaryNumerator a (g i)
  let w (i : Fin 5) := newtonLogNumeratorOfPolynomial 4 a (p i)
  let v (i : Fin 5) := newtonExceptionalLogNumeratorRestriction 4 ha a le_rfl (w i)
  have hW (i : Fin 5) :
      newtonExceptionalLogFraction 4 T a le_rfl (w i) = faceFourCoefficientToCommonForm T (g i) := by
    change newtonExceptionalLogFraction 4 (maximalFace a) a le_rfl
      (newtonLogNumeratorOfPolynomial 4 a (p i)) = _
    rw [newtonExceptionalLogFraction_of_polynomial]
    exact commonBoundaryFourFraction_eq_coefficient a (g i)
  have hV (i : Fin 5) : newtonExceptionalLogFraction 4 S a ha (r i • v i) =
      faceFourCoefficientToCommonForm S (r i • faceFourCoefficientRestriction ha (g i)) := by
    have hv : newtonExceptionalLogFraction 4 S a ha (v i) = newtonExceptionalLogFraction 4 T a le_rfl (w i) :=
      newtonExceptionalLogFraction_restrict 4 ha a le_rfl (w i)
    rw [newtonExceptionalLogFraction_smul, hv, hW,
      ← faceFourCoefficientToCommonForm_restrict ha (g i)]
    change faceScalarToCommonTorus S (r i) •
      faceFourCoefficientToCommonForm S (faceFourCoefficientRestriction ha (g i)) = _
    exact (faceFourCoefficientToCommonForm_smul S (r i) (faceFourCoefficientRestriction ha (g i))).symm
  have hx : ∑ i : Fin 5, r i • faceFourCoefficientRestriction ha (g i) = x := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · change r j • ((zeroPoleCoefficient (fourHeightIndex j)).presheaf.map
        (homOfLE (openFace_le ha)).op (g j j)) = x j
      rw [show g j j = z j from Pi.single_eq_same _ _]
      exact hr j
    · intro i _ hij
      change r i • ((zeroPoleCoefficient (fourHeightIndex j)).presheaf.map
        (homOfLE (openFace_le ha)).op (g i j)) = 0
      have hg : g i j = 0 := by
        unfold g
        exact Pi.single_eq_of_ne hij.symm _
      rw [hg, map_zero, smul_zero]
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  let y := ∑ i : Fin 5, r i • v i
  have hy : newtonExceptionalLogFraction 4 S a ha y = faceFourCoefficientToCommonForm S x := by
    change (fourFractionAddHom S a ha) y = (fourCoefficientCommonAddHom S) x
    rw [← hx, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => hV i)
  exact ⟨y, hy, fun z hz => newtonExceptionalLogFraction_injective 4 S a ha (hz.trans hy.symm)⟩

/-- The actual degree-four numerator attached to the five coefficients
on a Newton face. -/
def newtonFourNumerator_on_face (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (x : faceFourCoefficientSections S) :
    logNumeratorLattice (K := ℂ) 4 (newtonExceptionalSection S a ha) :=
  (existsUnique_newtonFourNumerator_on_face S a ha x).choose

theorem newtonFourNumerator_on_face_fraction (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (x : faceFourCoefficientSections S) :
    newtonExceptionalLogFraction 4 S a ha (newtonFourNumerator_on_face S a ha x) =
      faceFourCoefficientToCommonForm S x :=
  (existsUnique_newtonFourNumerator_on_face S a ha x).choose_spec.1

/-- The actual degree-four coefficient-to-Cartier section comparison
is natural on the complete affine face diagram of the Newton cover. -/
theorem newtonFourCoefficientCartierSection_restrict {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (x : faceFourCoefficientSections T) :
    (newtonExceptionalLogForms 4).val.map (homOfLE (openFace_le h)).op
      (newtonExceptionalLogSection 4 T a ha (newtonFourNumerator_on_face T a ha x)) =
    newtonExceptionalLogSection 4 S b hb
      (newtonFourNumerator_on_face S b hb (faceFourCoefficientRestriction h x)) := by
  apply newtonExceptionalLogSection_restrict_of_fraction_eq 4 h a b ha hb
  rw [newtonFourNumerator_on_face_fraction, newtonFourNumerator_on_face_fraction,
    faceFourCoefficientToCommonForm_restrict h x]

#print axioms existsUnique_newtonFourNumerator_on_face
#print axioms newtonFourCoefficientCartierSection_restrict

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
