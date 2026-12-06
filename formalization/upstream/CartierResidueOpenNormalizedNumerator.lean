import MumfordUpstream.CartierResidueOpenAlgebraSquare
import MumfordUpstream.CartierResidueRepresentativeTransport

/-! On the actual closed affine opens, the crossing residue with
invertible auxiliary equation becomes the single-divisor residue
of the numerator divided by that auxiliary equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} {C D : Scheme.{0}}
  (f : X ⟶ Y) [IsOpenImmersion f.left] (i : C ⟶ Y.left) (j : D ⟶ X.left)
  [IsClosedImmersion i] [IsClosedImmersion j]
  (u : D ⟶ C) (h : j ≫ f.left = u ≫ i) (U : X.left.affineOpens)

private abbrev V : Y.left.affineOpens := ⟨f.left ''ᵁ U.1,U.2.image_of_isOpenImmersion f.left⟩
private abbrev A := Γ(Y.left,(V f U).1)
private abbrev B := Γ(X.left,U.1)
private abbrev C' := Γ(C,i ⁻¹ᵁ (V f U).1)
private abbrev D' := Γ(D,j ⁻¹ᵁ U.1)
private abbrev a := logOpenImageAlgEquiv f U.1
private abbrev b := closedOpenSectionsMap f i j u h U.1
private abbrev p := closedSectionAlgebraMap Y i (V f U).1
private abbrev p' := closedSectionAlgebraMap X j U.1

local instance oldResidueOpenScalar : Algebra ℂ (C' f i U) :=
  specSectionScalarAlgebra (i ≫ Y.hom) (i ⁻¹ᵁ (V f U).1)
local instance newResidueOpenScalar : Algebra ℂ (D' j U) :=
  specSectionScalarAlgebra (j ≫ X.hom) (j ⁻¹ᵁ U.1)

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  (c : AffineCrossingData (A f U) ι) (d : AffineCrossingData (B U) κ)
  (hg : conormalIdeal Y i (op (V f U).1) = Ideal.span {c.g})
  (hg' : conormalIdeal X j (op U.1) = Ideal.span {d.g})
  (hG : d.g = a f U c.g)

include hG in
theorem affineClosedResidueNumerator_open_unit (q : ℕ) (s : (A f U)ˣ)
    (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t))
    (w' : logNumeratorLattice (K := ℂ) (q+1) (d.g*d.t))
    (hw : w'.val = a f U (↑(s⁻¹) : A f U) • exteriorFormsEquivOfAlgEquiv (a f U) (q+1) w.val) :
    (affineClosedResidueNumerator X j U d hg' q w').val =
      formsMap (CommAlgCat.ofHom (b f i j u h U)) q
        (p f i U (↑(s⁻¹) : A f U) • (affineClosedResidueNumerator Y i (V f U) c hg q w).val) := by
  let A₀ := A f U
  let B₀ := B U
  let C₀ := C' f i U
  let D₀ := D' j U
  let p₀ := p f i U
  let p₁ := p' j U
  let a₀ := a f U
  let b₀ := b f i j u h U
  let : Algebra A₀ C₀ := p₀.toRingHom.toAlgebra
  let : Algebra B₀ D₀ := p₁.toRingHom.toAlgebra
  let : IsScalarTower ℂ A₀ C₀ := IsScalarTower.of_algebraMap_eq (fun z => (p₀.commutes z).symm)
  let : IsScalarTower ℂ B₀ D₀ := IsScalarTower.of_algebraMap_eq (fun z => (p₁.commutes z).symm)
  obtain ⟨z,hz⟩ := residueRepresentative_exists c.frame c.normalIndex q c.g c.normalDerivative w.val
    (mem_logNumeratorLattice_mul c.frame (q+1) c.g c.t c.boundaryRegularOnStrict c.normalRegularOnBoundary w.val w.property).1
  let z' := a₀ (↑(s⁻¹) : A₀) • exteriorFormsEquivOfAlgEquiv a₀ q z
  have hz' : logResidueRepresentative q d.g w'.val z' := by
    rw [hw,hG]
    exact logResidueRepresentative_algEquiv_unit a₀ q c.g (Units.map a₀.toMonoidHom s) w.val z hz
  have hC := affineClosedResidueNumerator_of_rep Y i (V f U) c hg q w z hz
  have hD := affineClosedResidueNumerator_of_rep X j U d hg' q w' z' hz'
  change (affineClosedResidueNumerator Y i (V f U) c hg q w).val = coefficientExteriorMap ℂ A₀ C₀ q z at hC
  change (affineClosedResidueNumerator X j U d hg' q w').val = coefficientExteriorMap ℂ B₀ D₀ q z' at hD
  have hC' := LinearMap.congr_fun (coefficientExteriorMap_restrict A₀ C₀ q) z
  have hD' := LinearMap.congr_fun (coefficientExteriorMap_restrict B₀ D₀ q) z'
  change coefficientExteriorMap ℂ A₀ C₀ q z = formsMap (CommAlgCat.ofHom p₀) q z at hC'
  change coefficientExteriorMap ℂ B₀ D₀ q z' = formsMap (CommAlgCat.ofHom p₁) q z' at hD'
  rw [hC.trans hC',hD.trans hD']
  exact logResidue_closedSquare_unit a₀.toAlgHom b₀ p₀ p₁
    (closedOpenSectionsMap_square f i j u h U.1) q s z

#print axioms affineClosedResidueNumerator_open_unit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
