import MumfordUpstream.CartierResidueUnitClosedSection
import MumfordUpstream.CartierResidueOpenNormalizedNumerator

/-! The residue on the smaller actual affine closed section is the
restriction of the old residue after dividing by the old boundary unit. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5100000
set_option maxRecDepth 15000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} {C D : Scheme.{0}}
  (f : X ⟶ Y) [IsOpenImmersion f.left] (i : C ⟶ Y.left) (j : D ⟶ X.left)
  [IsClosedImmersion i] [IsClosedImmersion j]
  (u : D ⟶ C) (h : j ≫ f.left = u ≫ i) (U : X.left.affineOpens)

private abbrev V : Y.left.affineOpens := ⟨f.left ''ᵁ U.1,U.2.image_of_isOpenImmersion f.left⟩
private abbrev A := Γ(Y.left,(V f U).1)
private abbrev B := Γ(X.left,U.1)
private abbrev D₀ : Over complexBase := Over.mk (j ≫ X.hom)
local instance residueOpenUnitSourceAlgebra : Algebra ℂ Γ(C,i ⁻¹ᵁ (V f U).1) :=
  specSectionScalarAlgebra (i ≫ Y.hom) (i ⁻¹ᵁ (V f U).1)
local instance residueOpenUnitTargetAlgebra : Algebra ℂ Γ(D,j ⁻¹ᵁ U.1) :=
  specSectionScalarAlgebra (j ≫ X.hom) (j ⁻¹ᵁ U.1)
private abbrev b := closedOpenSectionsMap f i j u h U.1
private abbrev p := closedSectionAlgebraMap Y i (V f U).1

private abbrev Inv {S E : Scheme.{0}} (c : E ⟶ S) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  (c : AffineCrossingData (A f U) ι) (d : AffineCrossingData (B U) κ)
  (hg : conormalIdeal Y i (op (V f U).1) = Ideal.span {c.g})
  (hg' : conormalIdeal X j (op U.1) = Ideal.span {d.g})
  (hG : d.g = logOpenImageAlgEquiv f U.1 c.g)
  (F : X.left.IdealSheafData) (ht' : F.ideal U = Ideal.span {d.t})
  (hF : Inv (F.comap j).subschemeι) (hT : d.t = 1)

include hG hT in
theorem affineClosedResidueSection_open_unit (q : ℕ) (s : (A f U)ˣ)
    (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t))
    (w' : logNumeratorLattice (K := ℂ) (q+1) (d.g*d.t))
    (hw : w'.val = (logOpenImageAlgEquiv f U.1) (↑(s⁻¹) : A f U) •
      exteriorFormsEquivOfAlgEquiv (logOpenImageAlgEquiv f U.1) (q+1) w.val) :
    affineClosedResidueSection X j U d hg' F ht' hF q w' =
      (regularToCartierLogModule (D₀ j) (F.comap j).subschemeι q hF).val.app (op (j ⁻¹ᵁ U.1))
        (nativeExteriorSection (D₀ j) q (j ⁻¹ᵁ U.1)
          (formsMap (CommAlgCat.ofHom (b f i j u h U)) q
            (p f i U (↑(s⁻¹) : A f U) • (affineClosedResidueNumerator Y i (V f U) c hg q w).val))) := by
  let one : Γ(D,j ⁻¹ᵁ U.1)ˣ := 1
  have hu : closedSectionAlgebraMap X j U.1 d.t = (one : Γ(D,j ⁻¹ᵁ U.1)) := by
    rw [hT,map_one]
    rfl
  have hUnit := affineClosedResidueSection_unit X j U d hg' F ht' hF q w' one hu
  have hz := affineClosedResidueNumerator_open_unit f i j u h U c d hg hg' hG q s w w' hw
  refine hUnit.trans ?_
  apply congrArg ((regularToCartierLogModule (D₀ j) (F.comap j).subschemeι q hF).val.app (op (j ⁻¹ᵁ U.1)))
  apply congrArg (nativeExteriorSection (D₀ j) q (j ⁻¹ᵁ U.1))
  change (1 : Γ(D,j ⁻¹ᵁ U.1)) • (affineClosedResidueNumerator X j U d hg' q w').val = _
  simpa only [one_smul] using hz

#print axioms affineClosedResidueSection_open_unit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
