import MumfordUpstream.ActualDivisorSquare
import MumfordUpstream.AbelianProducts
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ProductCohomology

/-! # The middle Künneth projector on the actual abelian square -/

namespace Mumford.ActualDivisorSquare

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Cohomology.Singular.Functor
open Mumford.AbelianProducts Mumford.ExternalCupKoszul
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ProductPoints
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open scoped TensorProduct CategoryTheory.MonObj

noncomputable section

private abbrev P (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver
private abbrev X (A : AbelianVariety) := TopCat.of (P A × P A)
private abbrev Y (A : AbelianVariety) := Betti.Scheme.schemePointSpace (A.toOver ⊗ A.toOver)

private abbrev q₁ (A : AbelianVariety) : Y A ⟶ P A := TopCat.ofHom
  (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.mapContinuous (fst A.toOver A.toOver))
private abbrev q₂ (A : AbelianVariety) : Y A ⟶ P A := TopCat.ofHom
  (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.mapContinuous (snd A.toOver A.toOver))

private def productToPair (A : AbelianVariety) : Y A ⟶ X A :=
  TopCat.ofHom ((q₁ A).hom.prodMk (q₂ A).hom)

/-- Scheme points of the square and ordered pairs of points agree through the actual product morphisms. -/
def nativeSquarePointIso (A : AbelianVariety) : X A ≅ Y A where
  hom := nativeProductPointMap A A
  inv := productToPair A
  hom_inv_id := by
    ext p
    · exact congrArg (fun f : X A ⟶ P A => f p) (nativeProductPointMap_fst A A)
    · exact congrArg (fun f : X A ⟶ P A => f p) (nativeProductPointMap_snd A A)
  inv_hom_id := by
    ext p
    change lift (p ≫ fst A.toOver A.toOver) (p ≫ snd A.toOver A.toOver) = p
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

private def pairPullback (A : AbelianVariety) :
    (abelianProduct A A).variety.rationalCohomology 4 →ₗ[ℚ] Betti (X A) 4 :=
  (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (nativeSquarePointIso A).hom 4).hom

private def pairPushforward (A : AbelianVariety) :
    Betti (X A) 4 →ₗ[ℚ] (abelianProduct A A).variety.rationalCohomology 4 :=
  (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (nativeSquarePointIso A).inv 4).hom

private theorem pairPullback_pairPushforward (A : AbelianVariety) (c : Betti (X A) 4) :
    pairPullback A (pairPushforward A c) = c := by
  change (singularCohomologyPullback (ModuleCat.of ℚ ℚ) (nativeSquarePointIso A).hom 4)
    ((singularCohomologyPullback (ModuleCat.of ℚ ℚ) (nativeSquarePointIso A).inv 4) c) = c
  rw [OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ProductCohomology.singularCohomology_comp_apply,
    Iso.hom_inv_id, singularCohomologyPullback_id]
  rfl

/-- The actual external product embedding of the `(2,2)` summand. -/
def nativeSquareExternal22 (A : AbelianVariety) :
    A.variety.rationalCohomology 2 ⊗[ℚ] A.variety.rationalCohomology 2 →ₗ[ℚ]
      (abelianProduct A A).variety.rationalCohomology 4 :=
  (pairPushforward A).comp (externalCup TopCat.prodFst TopCat.prodSnd 2 2)

/-- The actual projection from the cohomology of the scheme product to
the tensor of its two degree-two groups. -/
def nativeSquareKunneth22 (A : AbelianVariety) :
    (abelianProduct A A).variety.rationalCohomology 4 →ₗ[ℚ]
      A.variety.rationalCohomology 2 ⊗[ℚ] A.variety.rationalCohomology 2 :=
  (abelianKunnethProjection22 A).comp (pairPullback A)

/-- The projector to the middle component in the Künneth decomposition. -/
def nativeSquareProjector22 (A : AbelianVariety) :
    Module.End ℚ ((abelianProduct A A).variety.rationalCohomology 4) :=
  (nativeSquareExternal22 A).comp (nativeSquareKunneth22 A)

theorem nativeSquareKunneth22_external (A : AbelianVariety)
    (z : A.variety.rationalCohomology 2 ⊗[ℚ] A.variety.rationalCohomology 2) :
    nativeSquareKunneth22 A (nativeSquareExternal22 A z) = z := by
  have h := pairPullback_pairPushforward A (externalCup TopCat.prodFst TopCat.prodSnd 2 2 z)
  change abelianKunnethProjection22 A
    (pairPullback A (pairPushforward A (externalCup TopCat.prodFst TopCat.prodSnd 2 2 z))) = _
  rw [h]
  letI := abelian_homology_finite A
  exact Mumford.ExternalKunneth.projection_externalCup (P A) (P A) 2 2 z

theorem nativeSquareProjector22_external (A : AbelianVariety)
    (z : A.variety.rationalCohomology 2 ⊗[ℚ] A.variety.rationalCohomology 2) :
    nativeSquareProjector22 A (nativeSquareExternal22 A z) = nativeSquareExternal22 A z := by
  simp only [nativeSquareProjector22, LinearMap.comp_apply, nativeSquareKunneth22_external]

theorem nativeSquareProjector22_idempotent (A : AbelianVariety) (c : (abelianProduct A A).variety.rationalCohomology 4) :
    nativeSquareProjector22 A (nativeSquareProjector22 A c) = nativeSquareProjector22 A c :=
  nativeSquareProjector22_external A _

theorem nativeSquareProjector22_external_baseChange (K : Type*) [Field K] [Algebra ℚ K]
    (A : AbelianVariety) (z : K ⊗[ℚ] (A.variety.rationalCohomology 2 ⊗[ℚ] A.variety.rationalCohomology 2)) :
    (nativeSquareProjector22 A).baseChange K ((nativeSquareExternal22 A).baseChange K z) =
      (nativeSquareExternal22 A).baseChange K z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp [map_add, hz, hw]
  | tmul a z => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, nativeSquareProjector22_external]

#print axioms nativeSquarePointIso
#print axioms nativeSquareKunneth22_external
#print axioms nativeSquareProjector22_external
#print axioms nativeSquareProjector22_idempotent
#print axioms nativeSquareProjector22_external_baseChange

end

end Mumford.ActualDivisorSquare
