import MumfordUpstream.AlgebraicConormalKernelRestriction

/-! Restricting an actual affine Cartier logarithmic form in a
single pole frame is restriction of its native affine numerator. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (A : Type) [CommRing A] [Algebra ℂ A]

private abbrev Z := affineComplexScheme A
private abbrev X := (Z A).left
private abbrev c (t : A) := affineDivisorSchemeInclusion A t
private abbrev K (q : ℕ) (t : A) := kernel (conormalWedgePresheaf (Z A) (c A t) q)
private abbrev R (U : (X A).Opensᵒᵖ) := sectionRing (Z A) U

local instance affineSectionComplex (U : (X A).Opensᵒᵖ) : Algebra ℂ (R A U) :=
  specSectionScalarAlgebra (Z A).hom U.unop

private theorem affineTopEquation_isRegular (t : A) (ht : IsRegular t) :
    IsRegular (affineTopEquation A t) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht

/-- The actual module section restricts to the sheafification of the
restricted numerator in the same Cartier frame. -/
theorem affineLogNumeratorSection_restriction_inFrame (q : ℕ) (t : A) (ht : IsRegular t)
    (U : (X A).Opens) (f : op (⊤ : (X A).Opens) ⟶ op U)
    (hU : conormalIdeal (Z A) (c A t) (op U) =
      Ideal.span {sectionRestriction (Z A) f (affineTopEquation A t)})
    (hR : IsRegular (sectionRestriction (Z A) f (affineTopEquation A t)))
    (w : logNumeratorLattice (K := ℂ) q t) :
    letI : Algebra (R A (op ⊤)) (R A (op U)) :=
      (sectionRestriction (Z A) f).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (R A (op ⊤)) (R A (op U)) :=
      IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction (Z A) f).commutes x).symm)
    let e := affineCartierLogModuleIsoSheafifiedKernel A q t ht
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (X A).ringCatSheaf.obj)
    let wU := logNumeratorRestriction (K := ℂ) (B := R A (op U)) q (affineTopEquation A t)
      ((affineTopLogNumeratorEquiv A q t).symm w)
    e.hom.val.app (op U) ((affineCartierLogModule A q t ht).val.map f
      (affineLogNumeratorSection A q t ht w)) =
      (adj.unit.app (K A q t)).app (op U)
        (conormalKernelSectionEquiv (Z A) (c A t) q (op U)
          (sectionRestriction (Z A) f (affineTopEquation A t)) hU hR wU) := by
  dsimp only
  let : Algebra (R A (op ⊤)) (R A (op U)) :=
    (sectionRestriction (Z A) f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R A (op ⊤)) (R A (op U)) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction (Z A) f).commutes x).symm)
  let e := affineCartierLogModuleIsoSheafifiedKernel A q t ht
  let F := affineCartierLogModule A q t ht
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (X A).ringCatSheaf.obj)
  let v := affineLogNumeratorSection A q t ht w
  let x := affineConormalKernelTopEquiv A q t ht w
  have h₀ : e.hom.val.app (op U) (F.val.map f v) =
      _root_.PresheafOfModules.map ((PresheafOfModules.sheafification
        (𝟙 (X A).ringCatSheaf.obj)).obj (K A q t)).val f
        (e.hom.val.app (op ⊤) v) :=
    PresheafOfModules.naturality_apply e.hom.val f v
  rw [h₀, affineLogNumeratorSection_inSheafification]
  have h₁ := PresheafOfModules.naturality_apply (adj.unit.app (K A q t)) f x
  refine h₁.symm.trans ?_
  apply congrArg ((adj.unit.app (K A q t)).app (op U))
  change (K A q t).map f (conormalKernelSectionEquiv (Z A) (c A t) q (op ⊤)
    (affineTopEquation A t) (affineTopConormalIdeal_principal A t)
    (affineTopEquation_isRegular A t ht) ((affineTopLogNumeratorEquiv A q t).symm w)) = _
  exact conormalKernelSectionEquiv_restrict (Z A) (c A t) q f (affineTopEquation A t)
    (affineTopConormalIdeal_principal A t) (affineTopEquation_isRegular A t ht) hU hR _

#print axioms affineLogNumeratorSection_restriction_inFrame

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
