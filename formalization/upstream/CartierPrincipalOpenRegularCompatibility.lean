import MumfordUpstream.CartierPrincipalOpenSectionIso
import MumfordUpstream.OrdinaryExteriorFromSpecSections
import MumfordUpstream.AffineRegularCartierSections
import MumfordUpstream.CartierRegularNumeratorInclusion

/-! The numerator-normalized affine comparison of Cartier logarithmic
modules sends the original inclusion of ordinary forms to the affine one. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.AffineQuasiCoherentSectionMaps
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {Y : Over complexBase} [Smooth Y.hom] {I : Y.left.IdealSheafData}
  (U : AffineLogDifferentialChart Y I)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι))

private abbrev A : CommRingCat.{0} := Γ(Y.left,U.U.1)
local instance chartComplex : Algebra ℂ (A U) := specSectionScalarAlgebra Y.hom U.U.1
local instance chartDifferentials : Module.Free (A U) Ω[(A U)⁄ℂ] := Module.Free.of_basis U.frame

private abbrev f := overAffineFromSpec Y U.U.2
private abbrev X := affineComplexScheme (A U)
private abbrev c := affineDivisorSchemeInclusion (A U) U.t
private abbrev H := affineDivisorSchemeInclusion_invertible (A U) U.t U.regular

theorem cartierPrincipalOpenSectionIso_comp_regular (q : ℕ) :
    (Scheme.Modules.restrictFunctor (f U).left).map (regularToCartierLogModule Y I.subschemeι q hI) ≫
      (cartierPrincipalOpenSectionIso U hI q).hom =
    (Exterior.OpenSheaf.exteriorOpenSheafIso (f U) q).hom ≫
      regularToCartierLogModule (X U) (c U) q (H U) := by
  let M := exteriorModuleSheaf Y q
  let N := cartierLogModule Y I.subschemeι q hI
  let r := regularToCartierLogModule Y I.subschemeι q hI
  let t := U.U.2.fromSpec
  let F := Scheme.Modules.restrictFunctor t
  let a := cartierPrincipalOpenSectionIso U hI q
  let b := Exterior.OpenSheaf.exteriorOpenSheafIso (f U) q
  let s := regularToCartierLogModule (X U) (c U) q (H U)
  let e := fromSpecModuleSectionsEquiv U.U.2 M
  let e' := fromSpecModuleSectionsEquiv U.U.2 N
  let : M.IsQuasicoherent := Smooth.ExteriorFrames.smooth_exteriorFormsModuleSheaf_quasicoherent Y q
  have hM : IsIso (M.restrict t).fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _
  apply hom_ext_of_sections hM
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨w,hw⟩ := (ordinaryFrame_bijective U q).surjective (e x)
  have hNative : nativeExteriorSection Y q U.U.1 w = e x := hw
  have hx : x = e.symm (nativeExteriorSection Y q U.U.1 w) := e.injective
    (hNative.symm.trans (e.apply_symm_apply _).symm)
  have hr := regularToCartierLogModule_affineNumerator Y I.subschemeι q U.U U.t U.conormal_principal
    U.regular hI w
  change r.val.app (op U.U.1) (nativeExteriorSection Y q U.U.1 w) =
    U.sections hI q (regularLogNumerator q U.t w) at hr
  have hMap : ((moduleSpecΓFunctor (R := A U)).map (F.map r)) x =
      (cartierPrincipalOpenSections U hI q).hom (regularLogNumerator q U.t w) := by
    apply e'.injective
    exact (fromSpecModuleSectionsEquiv_naturality Y U.U.2 M N r x).trans
      ((congrArg (r.val.app (op U.U.1)) hNative.symm).trans
        (hr.trans (e'.apply_symm_apply _).symm))
  have hb : b.hom.val.app (op ⊤) x = affineOrdinaryExteriorSection (A U) q w :=
    (congrArg (b.hom.val.app (op ⊤)) hx).trans (nativeExteriorSection_fromSpec Y U.U.2 q w)
  change a.hom.val.app (op ⊤) ((moduleSpecΓFunctor (R := A U)).map (F.map r) x) =
    s.val.app (op ⊤) (b.hom.val.app (op ⊤) x)
  rw [hMap,hb]
  exact (cartierPrincipalOpenSectionIso_top U hI q (regularLogNumerator q U.t w)).trans
    (affineRegularInclusion_section (A U) q U.t U.regular w).symm

#print axioms cartierPrincipalOpenSectionIso_comp_regular

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
