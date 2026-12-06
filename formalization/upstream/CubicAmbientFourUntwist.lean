import MumfordUpstream.CubicAmbientTwistCech
import MumfordUpstream.CubicProjectiveSimplePoleVanishing

/-! The untwisted fourth forms on an affine-base chart of the ambient
projective bundle. The previously constructed twisted Euler comparison
also determines the ordinary sheaf in the degrees used by localization. -/

namespace MumfordUpstream.CubicAmbientFourUntwist

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleLocalFrames
open CubicProjectiveSimplePoleSections CubicProjectiveSimplePoleMorphisms
open CubicProjectiveSimplePoleVanishing CubicRelativeEuler
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective
open CubicAmbientTwistCech

noncomputable section

set_option maxHeartbeats 2200000

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : SymmetricCategory X.Modules := Monoidal.Scheme.Modules.symmetricCategory X

variable (R : Type) [CommRing R]

private abbrev X := relativeProjectiveFour R
private abbrev I := TwistPowers.MvPolynomial.coordinateHyperplaneIdealModulePower (R := R) (0 : Fin 5)
private abbrev P := TwistPowers.MvPolynomial.coordinateHyperplanePoleSheafPower (R := R) (0 : Fin 5)

private def idealPowers_addIso (m : ℕ) :
    ∀ n : ℕ, I R (m+n) ≅ I R m ⊗ I R n
  | 0 => (ρ_ (I R m)).symm
  | n+1 => (idealPowers_addIso m n ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _

private def negativeThreeBundle : Line.Bundles.LineBundle (X R) where
  sheaf := relativeTwist R (-3)
  locallyTrivial x := by
    obtain ⟨i, hi⟩ := (relativeChartCover R).exists_mem x
    refine ⟨relativeChart R i, hi, ⟨?_⟩⟩
    exact ((Scheme.Modules.restrictFunctorIsoPullback (relativeChart R i).ι).symm.app
      (relativeTwist R (-3))) ≪≫
      TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := R) i 0 (-3)

private abbrev T := (LineBundle.TensorEquivalence.lineBundleTensorEquivalence (negativeThreeBundle R)).functor

private def negativeTwistIso (m : ℕ) :
    (T R).obj (I R m) ≅ I R (3+m) := (idealPowers_addIso R 3 m).symm

private def cancelThree (M : (X R).Modules) :
    (T R).obj (M ⊗ relativeTwist R 3) ≅ M :=
  (BraidedCategory.braiding (I R 3) (M ⊗ P R 3)) ≪≫
    α_ M (P R 3) (I R 3) ≪≫
    (Iso.refl M ⊗ᵢ ((BraidedCategory.braiding (P R 3) (I R 3)) ≪≫
      TwistShiftIso.MvPolynomial.coordinateHyperplanePowerCancellationIso (R := R) (0 : Fin 5) 3)) ≪≫
    ρ_ M

private theorem cohomologySubsingleton_of_iso {A B : (X R).Modules} (e : A ≅ B) (q : ℕ)
    (h : Subsingleton (AffineH.Projective.H A q)) : Subsingleton (AffineH.Projective.H B q) := by
  let eH := (AffineH.Projective.zariskiFunctor (X R) q).mapIso e
  exact ⟨fun a b => (ConcreteCategory.bijective_of_isIso eH.inv).1 (@Subsingleton.elim _ h _ _)⟩

private theorem cohomologySubsingleton_biproduct {ι : Type} [Finite ι]
    (A : ι → (X R).Modules) (q : ℕ)
    (h : ∀ i, Subsingleton (AffineH.Projective.H (A i) q)) :
    Subsingleton (AffineH.Projective.H (⨁ A) q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let G := AffineH.Projective.zariskiFunctor (X R) q
  change Subsingleton (G.obj (⨁ A))
  apply AddCommGrpCat.isZero_iff_subsingleton.mp
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← G.map_id, ← biproduct.total, G.map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hi : IsZero (G.obj (A i)) := AddCommGrpCat.isZero_iff_subsingleton.mpr (h i)
  rw [G.map_comp,hi.eq_of_tgt (G.map (biproduct.π A i)) 0,zero_comp]

private theorem twistedMinusFour_vanish (q : ℕ) (hq : q < 4) :
    Subsingleton (AffineH.Projective.H ((T R).obj (relativeTwist R (-1))) q) := by
  let e : relativeTwist R (-4) ≅ I R 4 :=
    eqToIso (TwistPowers.MvPolynomial.coordinateHyperplaneTwist_negSucc (R := R) (0 : Fin 5) 3)
  let e' : ((T R).obj (relativeTwist R (-1))) ≅ I R 4 := negativeTwistIso R 1
  have h : Subsingleton (AffineH.Projective.H (relativeTwist R (-4)) q) :=
    relativeNegativeTwist_cohomology_subsingleton R 0 (-4) (by decide) q hq
  exact cohomologySubsingleton_of_iso R (e ≪≫ e'.symm) q h

private theorem twistedMinusFive_vanish (q : ℕ) (hq : q < 4) :
    Subsingleton (AffineH.Projective.H ((T R).obj (relativeTwist R (-2))) q) := by
  let e : relativeTwist R (-5) ≅ I R 5 :=
    eqToIso (TwistPowers.MvPolynomial.coordinateHyperplaneTwist_negSucc (R := R) (0 : Fin 5) 4)
  let e' : ((T R).obj (relativeTwist R (-2))) ≅ I R 5 := negativeTwistIso R 2
  have h : Subsingleton (AffineH.Projective.H (relativeTwist R (-5)) q) :=
    relativeNegativeTwist_cohomology_subsingleton R 0 (-5) (by decide) q hq
  exact cohomologySubsingleton_of_iso R (e ≪≫ e'.symm) q h

private theorem cohomologySubsingleton_cokernel (q : ℕ) (hq : q < 3) :
    Subsingleton (AffineH.Projective.H ((T R).obj (relativeEulerCokernel R)) q) := by
  let f := relativeEulerMap R
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact := ⟨ShortComplex.cokernelSequence_exact f⟩
  let F := UnderlyingAdditiveSheafExactness.ModuleSheaf.toSheaf (X R)
  let G := T R
  let : G.Additive := G.additive_of_preserves_binary_products
  let C := S.map G
  have hS := (hs.map_of_exact G).map_of_exact F
  have h₁ : Subsingleton (AffineH.Projective.H C.X₁ (q+1)) :=
    twistedMinusFive_vanish R (q+1) (by omega)
  let B := G.obj ∘ relativeEulerSummands R
  have hB (i : Fin 5) : Subsingleton (AffineH.Projective.H (B i) q) :=
    twistedMinusFour_vanish R q (by omega)
  let eB : (⨁ B) ≅ C.X₂ := (G.mapBiproduct (relativeEulerSummands R)).symm
  have h₂ : Subsingleton (AffineH.Projective.H C.X₂ q) :=
    cohomologySubsingleton_of_iso R eB q (cohomologySubsingleton_biproduct R B q hB)
  let : Subsingleton (Sheaf.H ((S.map G).map F).X₁ (q+1)) := h₁
  let : Subsingleton (Sheaf.H ((S.map G).map F).X₂ q) := h₂
  change Subsingleton (Sheaf.H ((S.map G).map F).X₃ q)
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  obtain ⟨y, hy⟩ := Exact.CategoryTheory.Sheaf.H.longSequence_exact₃_explicit hS q (q+1) rfl x
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0,map_zero] at hy
  exact hy.symm

variable [Algebra ℂ R]

/-- The ordinary fourth-form sheaf on the actual affine-base chart has no
cohomology in degrees zero, one and two. -/
theorem absoluteFourForms_cohomology_subsingleton (A : AbsoluteCoordinateFrames R) (q : ℕ) (hq : q < 3) :
    Subsingleton (AffineH.Projective.H (absoluteForms R) q) := by
  let G := T R
  let : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
  let : G.Additive := G.additive_of_preserves_binary_products
  let eA := @asIso _ _ _ _ (relativeSimplePoleComparison A) (relativeSimplePoleComparison_isIso A)
  let e := (G.mapBiprod (relativeTwist R (-2)) (relativeEulerCokernel R)).symm ≪≫
    G.mapIso eA ≪≫ cancelThree R (absoluteForms R)
  apply cohomologySubsingleton_of_iso R e
  let H := AffineH.Projective.zariskiFunctor (X R) q
  have h₁ : IsZero (H.obj (G.obj (relativeTwist R (-2)))) := AddCommGrpCat.isZero_iff_subsingleton.mpr
    (twistedMinusFive_vanish R q (by omega))
  have h₂ : IsZero (H.obj (G.obj (relativeEulerCokernel R))) := AddCommGrpCat.isZero_iff_subsingleton.mpr
    (cohomologySubsingleton_cokernel R q hq)
  apply AddCommGrpCat.isZero_iff_subsingleton.mp
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← H.map_id, ← biprod.total, H.map_add, H.map_comp, H.map_comp]
  rw [h₁.eq_of_tgt (H.map biprod.fst) 0,h₂.eq_of_tgt (H.map biprod.snd) 0,zero_comp,zero_comp,add_zero]

#print axioms absoluteFourForms_cohomology_subsingleton

end

end MumfordUpstream.CubicAmbientFourUntwist
