import MumfordUpstream.GenericFormFaithfulness
import MumfordUpstream.ExteriorFractionInjection

/-! Detection of the original presheaf differential forms by the fraction
field of an affine chart. -/

namespace MumfordUpstream.GenericRawFormInjection

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open MumfordUpstream.GenericFormFaithfulness MumfordUpstream.ExteriorFractionInjection

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

theorem rawFormPullback_injective_of_fractionField
    {X Y : Over complexBase} (g : X ⟶ Y) (U : Y.left.Opens) (k : ℕ)
    [IsDomain Γ(Y.left, U)] (hfield : IsField Γ(X.left, g.left ⁻¹ᵁ U))
    [Module.Free Γ(Y.left, U) Ω[Γ(Y.left, U)⁄ℂ]]
    (hfrac : letI := (Algebraic.Sheaves.sectionPullback g U).toRingHom.toAlgebra
      IsFractionRing Γ(Y.left, U) Γ(X.left, g.left ⁻¹ᵁ U)) :
    Function.Injective ((rawFormPullback g (k : ℤ)).app (op U)) := by
  let R := Γ(Y.left, U)
  let L := Γ(X.left, g.left ⁻¹ᵁ U)
  let : Field L := hfield.toField
  let s := Algebraic.Sheaves.sectionPullback g U
  let : Algebra R L := s.toRingHom.toAlgebra
  let : IsFractionRing R L := hfrac
  let : IsScalarTower ℂ R L := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun z => (s.commutes z).symm)
  have hf : Function.Injective (formsMap (CommAlgCat.ofHom s) k) :=
    exterior_fractionMap_injective R L k
  have hp : Function.Injective (Algebraic.Forms.pullback s k) := by
    intro x y h
    apply (Exterior.Forms.exteriorFormsEquiv R k).injective
    apply hf
    rw [← Exterior.Forms.exteriorFormsEquiv_naturality,
      ← Exterior.Forms.exteriorFormsEquiv_naturality, h]
  let e := ComplexShape.embeddingUpIntGE 0
  let p := Algebraic.Forms.complexPullback s
  have hk : e.f k = (k : ℤ) := by simp [e, ComplexShape.embeddingUpIntGE]
  change Function.Injective ((HomologicalComplex.extendMap p e).f (k : ℤ))
  rw [HomologicalComplex.extendMap_f p e hk]
  let E := Algebraic.Forms.algebraicDeRhamComplex R
  let F := Algebraic.Forms.algebraicDeRhamComplex L
  let Eiso := E.extendXIso e hk
  let Fiso := F.extendXIso e hk
  have hinjE := ((ConcreteCategory.isIso_iff_bijective Eiso.hom).mp inferInstance).1
  have hinjF := ((ConcreteCategory.isIso_iff_bijective Fiso.inv).mp inferInstance).1
  exact hinjF.comp (hp.comp hinjE)

#print axioms rawFormPullback_injective_of_fractionField

end
end MumfordUpstream.GenericRawFormInjection
