import MumfordUpstream.AlgebraicConormalKernelSections

/-! Restriction of a principal logarithmic numerator agrees with
restriction in the conormal presheaf kernel. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (Z : Over complexBase) {E : Scheme} (c : E ⟶ Z.left)

local instance (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

theorem conormalKernelSectionEquiv_restrict (q : ℕ) {U V : Z.left.Opensᵒᵖ} (f : U ⟶ V)
    (t : sectionRing Z U) (hU : conormalIdeal Z c U = Ideal.span {t}) (ht : IsRegular t)
    (hV : conormalIdeal Z c V = Ideal.span {sectionRestriction Z f t})
    (ht' : IsRegular (sectionRestriction Z f t)) (w : logNumeratorLattice (K := ℂ) q t) :
    letI : Algebra (sectionRing Z U) (sectionRing Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (sectionRing Z U) (sectionRing Z V) :=
      IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
    (kernel (conormalWedgePresheaf Z c q)).map f (conormalKernelSectionEquiv Z c q U t hU ht w) =
      conormalKernelSectionEquiv Z c q V (sectionRestriction Z f t) hV ht'
        (logNumeratorRestriction (K := ℂ) (B := sectionRing Z V) q t w) := by
  dsimp only
  let : Algebra (sectionRing Z U) (sectionRing Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (sectionRing Z U) (sectionRing Z V) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  let G := conormalWedgePresheaf Z c q
  let T := PresheafOfModulesOfCommRing.Monoidal.tensorObj (conormalIdealPresheaf Z c) (exteriorModulePresheaf Z q)
  let s := conormalKernelSectionEquiv Z c q U t hU ht w
  let w' := logNumeratorRestriction (K := ℂ) (B := sectionRing Z V) q t w
  apply conormalPresheafKernel_inclusion_injective Z c q V
  have hnat := PresheafOfModules.naturality_apply (kernel.ι G) f s
  change (kernel.ι G).app V ((kernel G).map f s) = T.map f ((kernel.ι G).app U s) at hnat
  rw [hnat]
  change T.map f ((kernel.ι G).app U (conormalKernelSectionEquiv Z c q U t hU ht w)) =
    (kernel.ι G).app V (conormalKernelSectionEquiv Z c q V (sectionRestriction Z f t) hV ht' w')
  rw [conormalKernelSectionEquiv_inclusion, conormalKernelSectionEquiv_inclusion,
    principalConormalTensorFrame_apply, principalConormalTensorFrame_apply]
  let a := chosenPrincipalGenerator (conormalIdeal Z c U) t hU
  let a' := chosenPrincipalGenerator (conormalIdeal Z c V) (sectionRestriction Z f t) hV
  have hmap := PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
    (M₁ := conormalIdealPresheaf Z c) (M₂ := exteriorModulePresheaf Z q) f a w.val
  change T.map f (a ⊗ₜ[sectionRing Z U] w.val) = a' ⊗ₜ[sectionRing Z V] w'.val
  exact hmap.trans (congrArg₂ (TensorProduct.tmul (sectionRing Z V)) rfl
    (sectionCoefficientExterior_eq Z f q w.val))

#print axioms conormalKernelSectionEquiv_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
