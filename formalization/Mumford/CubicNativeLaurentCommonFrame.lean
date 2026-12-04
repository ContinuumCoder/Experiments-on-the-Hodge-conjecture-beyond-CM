import Mumford.CubicNativeLaurentFour
import Mumford.CubicNativeLaurentTop
import OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms

/-! The original four- and five-form expressions are restrictions of
one native exterior form on the character torus common to the charts. -/

namespace Mumford.Cubic.Toric

open CategoryTheory KaehlerDifferential
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section
set_option maxHeartbeats 4000000

private def originalCoordinateCharacter (k : Fin 5) : LatticeCharacter := Pi.single k 1

def originalTorusCoordinateUnit (k : Fin 5) : LaurentRingˣ where
  val := AddMonoidAlgebra.single (originalCoordinateCharacter k) 1
  inv := AddMonoidAlgebra.single (- originalCoordinateCharacter k) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single,neg_add_cancel,one_mul]; rfl

private theorem originalCoordinateCharacter_chartPowers (a : Fin 29) (j k : Fin 5) :
    chartCharacterPowers a (originalCoordinateCharacter k) j = ray ((chart a).point j) k := by
  rw [chartCharacterPowers_eq_pairing]
  unfold characterPairing originalCoordinateCharacter
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem nativeLaurentTorusAlgEquiv_originalCoordinateUnit (a : Fin 29) (k : Fin 5) :
    Units.map (nativeLaurentTorusAlgEquiv a).toMonoidHom (originalTorusCoordinateUnit k) =
      monomialCoordinateUnit a k := by
  apply Units.ext
  change nativeLaurentTorusEquiv a (AddMonoidAlgebra.single (originalCoordinateCharacter k) 1) = _
  rw [nativeLaurentTorusEquiv_single_one]
  have h : chartCharacterPowers a (originalCoordinateCharacter k) =
      fun j => (ray ((chart a).point j) k : ℤ) :=
    funext fun j => originalCoordinateCharacter_chartPowers a j k
  rw [h]
  simp only [torusLaurentMonomial,monomialCoordinateUnit,zpow_natCast]

private theorem oneFormsMap_unitLogDifferential {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (u : Aˣ) :
    oneFormsMap (CommAlgCat.ofHom f) (unitLogDifferential (K := ℂ) u) =
      unitLogDifferential (K := ℂ) (Units.map f.toMonoidHom u) := by
  rw [unitLogDifferential,oneFormsMap_smul,oneFormsMap_D,unitLogDifferential]
  rfl

private theorem originalTorusCoordinate_dlog (a : Fin 29) (k : Fin 5) :
    oneFormsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom)
        (unitLogDifferential (K := ℂ) (originalTorusCoordinateUnit k)) =
      unitLogDifferential (K := ℂ) (monomialCoordinateUnit a k) := by
  exact (oneFormsMap_unitLogDifferential (nativeLaurentTorusAlgEquiv a).toAlgHom
    (originalTorusCoordinateUnit k)).trans
    (congrArg (unitLogDifferential (K := ℂ)) (nativeLaurentTorusAlgEquiv_originalCoordinateUnit a k))

def intrinsicLaurentFour (g : Fin 5 → LaurentRing) : ⋀[LaurentRing]^4 Ω[LaurentRing⁄ℂ] :=
  ∑ k, (g k * algebraMap ℂ LaurentRing (signOfOmission k)) •
    exteriorPower.ιMulti LaurentRing 4 (fun j =>
      unitLogDifferential (K := ℂ) (originalTorusCoordinateUnit (k.succAbove j)))

private theorem originalOrientedFrame_single (a : Fin 29) (k : Fin 5) :
    orientedOriginalTorusFour a (Pi.single k 1) =
      algebraMap ℂ (NewtonChartTorus a) (signOfOmission k) • oldLogFourWedge a k := by
  unfold orientedOriginalTorusFour
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem intrinsicLaurentFour_restrict (a : Fin 29) (g : Fin 5 → LaurentRing) :
    formsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom) 4 (intrinsicLaurentFour g) =
      originalLaurentFour a g := by
  simp only [intrinsicLaurentFour,originalLaurentFour,map_sum,originalOrientedFrame_single]
  apply Finset.sum_congr rfl
  intro k _
  let f := CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom
  let w (i : Fin 4) := unitLogDifferential (K := ℂ) (originalTorusCoordinateUnit (k.succAbove i))
  have hS := formsMap_smul f 4 (g k * algebraMap ℂ LaurentRing (signOfOmission k))
    (exteriorPower.ιMulti LaurentRing 4 w)
  have hW := formsMap_mk f 4 w
  change formsMap f 4 ((g k * algebraMap ℂ LaurentRing (signOfOmission k)) • exteriorPower.ιMulti LaurentRing 4 w) = _
  rw [hS,hW]
  have hD : (fun i => oneFormsMap f (w i)) =
      fun i => unitLogDifferential (K := ℂ) (monomialCoordinateUnit a (k.succAbove i)) :=
    funext fun i => originalTorusCoordinate_dlog a (k.succAbove i)
  rw [hD]
  have h := (nativeLaurentTorusAlgEquiv a).commutes (signOfOmission k)
  change nativeLaurentTorusAlgEquiv a (g k * algebraMap ℂ LaurentRing (signOfOmission k)) • oldLogFourWedge a k =
    nativeLaurentTorusEquiv a (g k) •
      (algebraMap ℂ (NewtonChartTorus a) (signOfOmission k) • oldLogFourWedge a k)
  rw [map_mul,h,smul_smul]
  rfl

def intrinsicLaurentTop (g : LaurentRing) : ⋀[LaurentRing]^5 Ω[LaurentRing⁄ℂ] :=
  g • exteriorPower.ιMulti LaurentRing 5 (fun j => unitLogDifferential (K := ℂ) (originalTorusCoordinateUnit j))

theorem intrinsicLaurentTop_restrict (a : Fin 29) (g : LaurentRing) :
    formsMap (CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom) 5 (intrinsicLaurentTop g) =
      nativeLaurentTorusEquiv a g • originalTorusVolume a := by
  let f := CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom
  let w (i : Fin 5) := unitLogDifferential (K := ℂ) (originalTorusCoordinateUnit i)
  have hS := formsMap_smul f 5 g (exteriorPower.ιMulti LaurentRing 5 w)
  have hW := formsMap_mk f 5 w
  change formsMap f 5 (g • exteriorPower.ιMulti LaurentRing 5 w) = _
  rw [hS,hW]
  have hD : (fun i => oneFormsMap f (w i)) =
      fun i => unitLogDifferential (K := ℂ) (monomialCoordinateUnit a i) :=
    funext fun i => originalTorusCoordinate_dlog a i
  rw [hD]
  rfl

#print axioms intrinsicLaurentFour_restrict
#print axioms intrinsicLaurentTop_restrict

end
end Mumford.Cubic.Toric
