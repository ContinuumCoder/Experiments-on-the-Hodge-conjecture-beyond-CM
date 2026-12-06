import MumfordUpstream.CartierLogAdditionalDivisorSheaf
import MumfordUpstream.CartierRegularNumeratorComparison

/-! Adding a Cartier boundary agrees with the intrinsic inclusion on
ordinary exterior forms. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

attribute [local instance] sectionAlgebra

private abbrev H {Y : Over complexBase} (I : Y.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)

theorem cartierLogAdditionalDivisorInclusion_comp_regular {Y : Over complexBase}
    {E G : Y.left.IdealSheafData} (hE : H E) (hT : H (G*E))
    (hB : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E G => U.U.1))) (q : ℕ) :
    regularToCartierLogModule Y E.subschemeι q hE ≫ cartierLogAdditionalDivisorInclusion hE hT q hB =
      regularToCartierLogModule Y (G*E).subschemeι q hT := by
  apply ModuleSheafBasisGluing.hom_ext (fun U : AdditionalDivisorChart Y E G => U.U.1) hB _ _
  intro U x
  obtain ⟨w,rfl⟩ := (ordinaryFrame_bijective U.base q).surjective x
  let W := op U.U.1
  let r := regularToCartierLogModule Y E.subschemeι q hE
  let r' := regularToCartierLogModule Y (G*E).subschemeι q hT
  let f := cartierLogAdditionalDivisorInclusion hE hT q hB
  let η := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 Y.left.ringCatSheaf.obj)).unit.app (exteriorModulePresheaf Y q)).app W
  change f.val.app W (r.val.app W (η w)) = r'.val.app W (η w)
  have he : r.val.app W (η w) = U.base.sections hE q (regularLogNumerator q U.t w) :=
    regularToCartierLogModule_affineNumerator Y E.subschemeι q U.U U.t U.base.conormal_principal U.t_regular hE w
  have ht : r'.val.app W (η w) = U.total.sections hT q (regularLogNumerator q (U.g*U.t) w) :=
    regularToCartierLogModule_affineNumerator Y (G*E).subschemeι q U.U (U.g*U.t)
      U.total.conormal_principal U.total.regular hT w
  have hw : logNumeratorAdditionalDivisor q U.g U.t (regularLogNumerator q U.t w) =
      regularLogNumerator q (U.g*U.t) w :=
    Subtype.ext (smul_smul U.g U.t w)
  exact (congrArg (f.val.app W) he).trans
    ((cartierLogAdditionalDivisorInclusion_app hE hT q hB U _).trans
      ((congrArg (U.total.sections hT q) hw).trans ht.symm))

#print axioms cartierLogAdditionalDivisorInclusion_comp_regular

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
