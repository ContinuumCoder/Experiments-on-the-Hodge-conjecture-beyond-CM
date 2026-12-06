import MumfordUpstream.CubicWitnessFreeHartogs
import MumfordUpstream.CubicProjectiveAbsoluteCharts
import OAI.AlgebraicGeometry.Comparison.Betti.Affine.ExteriorQuasicoherent

/-! Algebraic forms extend through the two points of the affine witness chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic.Toric
open CubicProjectiveAbsoluteCharts
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev S := Spec (CommRingCat.of NewtonAmbientRing)
private abbrev U := witnessFiniteAffineEmbedding ⁻¹ᵁ witnessModelOutside
private abbrev f := CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)
private abbrev Z : Over complexBase := Over.mk (Spec.map f)
private abbrev R := Affine.ExteriorRestrictions.globalCoordinateAlgebra Z
private abbrev F (q : ℕ) := Exterior.ModuleSheaf.exteriorFormsModuleSheaf Z q

private def witnessFiniteGlobalCoordinateEquiv : R ≃ₐ[ℂ] NewtonAmbientRing where
  toRingEquiv := (Scheme.ΓSpecIso (.of NewtonAmbientRing)).commRingCatIsoToRingEquiv
  commutes' c := by
    have he : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec.map f).appTop ≫
        (Scheme.ΓSpecIso (.of NewtonAmbientRing)).hom = f := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom he c

private def witnessFiniteExteriorFrame (q : ℕ) :
    F q ≅ SheafOfModules.free (R := S.ringCatSheaf) (Set.powersetCard (Fin 5) q) := by
  let b := transportKaehlerBasis (A := R) (B := CommAlgCat.of ℂ NewtonAmbientRing)
    witnessFiniteGlobalCoordinateEquiv (mvPolynomialBasis ℂ (Fin 5))
  let : IsAffine Z.left := inferInstanceAs (IsAffine S)
  exact (Affine.ExteriorQuasicoherent.affineExteriorFreeIso Z b q).symm

/-- Algebraic differential forms of every degree on the complement
of the two centers extend uniquely across both centers. -/
theorem witnessFiniteAffine_exterior_hartogs (q : ℕ)
    (x : Γ(F q,U)) :
    ∃! y : Γ(F q,⊤), (F q).val.map (homOfLE (le_top : U ≤ ⊤)).op y = x :=
  witnessFiniteAffine_framed_hartogs (witnessFiniteExteriorFrame q) x

#print axioms witnessFiniteAffine_exterior_hartogs

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
