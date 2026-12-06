import MumfordUpstream.AffineLogMeridianNormalization
import MumfordUpstream.AffineResidueClosedSection

/-! The ordinary residue of a local logarithmic meridian is the unit,
including when its displayed Cartier equation has an extra unit. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev exteriorUnit (A : Type) [CommRing A] [Algebra ℂ A] : ⋀[A]^0 Ω[A⁄ℂ] :=
  exteriorPower.ιMulti A 0 (fun j => Fin.elim0 j)

private theorem crossingMeridian_residueRepresentative {A : Type} [CommRing A] [Algebra ℂ A] (g t : A) :
    logResidueRepresentative 0 g (nativeLogMeridian (g*t)).val (t • exteriorUnit A) := by
  refine ⟨(nativeLogMeridian t).val,?_⟩
  apply (exteriorPower.oneEquiv A Ω[A⁄ℂ]).injective
  simp only [nativeLogMeridian_val, map_add, map_smul,
    logNumeratorMap_ιMulti, exteriorPower.oneEquiv_ιMulti, Derivation.leibniz]
  have h : Fin.cons (D ℂ A g) (fun j : Fin 0 => j.elim0) = (fun _ : Fin 1 => D ℂ A g) := by
    funext j
    fin_cases j
    rfl
  rw [h,exteriorPower.oneEquiv_ιMulti,add_comm]

attribute [local instance] sectionAlgebra

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (U : Y.left.affineOpens) {ι : Type} [Fintype ι] [LinearOrder ι]
  (c : AffineCrossingData Γ(Y.left,U.1) ι)
  (hg : conormalIdeal Y i (op U.1) = Ideal.span {c.g})

private abbrev B := Γ((Over.mk (i ≫ Y.hom)).left,i ⁻¹ᵁ U.1)
private abbrev p := closedSectionAlgebraMap Y i U.1

/-- Normal contraction of the actual total-equation meridian restricts
the remaining equation as its coefficient on the strict divisor. -/
theorem affineClosedResidueNumerator_meridian :
    (affineClosedResidueNumerator Y i U c hg 0 (nativeLogMeridian (c.g*c.t))).val =
      p Y i U c.t • exteriorUnit (B Y i U) := by
  let A₀ := Γ(Y.left,U.1)
  let B₀ := B Y i U
  let φ := p Y i U
  let : Algebra A₀ B₀ := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ A₀ B₀ := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  rw [affineClosedResidueNumerator_of_rep Y i U c hg 0 _ _ (crossingMeridian_residueRepresentative c.g c.t)]
  rw [map_smul,← algebraMap_smul B₀,coefficientExteriorMap_mk]
  rfl

#print axioms affineClosedResidueNumerator_meridian

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
