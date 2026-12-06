import MumfordUpstream.CartierLogAdditionalDivisor
import MumfordUpstream.CartierLogDifferentialBasis

/-! The inclusion of logarithmic modules for the addition of an effective
Cartier divisor is defined on the actual scheme by the numerator map. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (Z : Over complexBase) (E G : Z.left.IdealSheafData)

private abbrev R (U : Z.left.Opens) := sectionRing Z (op U)
private abbrev H (I : Z.left.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Z.left.IdealSheafData) (h : H Z I) (q : ℕ) :=
  cartierLogModule Z I.subschemeι q h

local instance additionalDivisorAffineComplex (U : Z.left.Opens) : Algebra ℂ (R Z U) :=
  specSectionScalarAlgebra Z.hom U

structure AdditionalDivisorChart where
  U : Z.left.affineOpens
  t : R Z U.1
  g : R Z U.1
  t_regular : IsRegular t
  g_regular : IsRegular g
  t_principal : E.ideal U = Ideal.span {t}
  g_principal : G.ideal U = Ideal.span {g}
  free : Module.Free (R Z U.1) Ω[R Z U.1⁄ℂ]
  finite : Module.Finite (R Z U.1) Ω[R Z U.1⁄ℂ]

variable {Z E G}

abbrev AdditionalDivisorChart.base (U : AdditionalDivisorChart Z E G) :
    AffineLogDifferentialChart Z E := by
  let : Module.Free (R Z U.U.1) Ω[R Z U.U.1⁄ℂ] := U.free
  let : Module.Finite (R Z U.U.1) Ω[R Z U.U.1⁄ℂ] := U.finite
  exact affineLogChart_of_freeDifferentials Z E U.U U.t U.t_regular U.t_principal

abbrev AdditionalDivisorChart.total (U : AdditionalDivisorChart Z E G) :
    AffineLogDifferentialChart Z (G*E) := by
  let : Module.Free (R Z U.U.1) Ω[R Z U.U.1⁄ℂ] := U.free
  let : Module.Finite (R Z U.U.1) Ω[R Z U.U.1⁄ℂ] := U.finite
  refine affineLogChart_of_freeDifferentials Z (G*E) U.U (U.g*U.t) (U.g_regular.mul U.t_regular) ?_
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, U.g_principal, U.t_principal,
    Ideal.span_singleton_mul_span_singleton]

theorem additionalDivisorChart_isBasis [Smooth Z.hom]
    (hLocal : ∀ x : Z.left, ∃ U : Z.left.affineOpens, x ∈ U.1 ∧
      ∃ t g : R Z U.1, IsRegular t ∧ IsRegular g ∧
        E.ideal U = Ideal.span {t} ∧ G.ideal U = Ideal.span {g}) :
    Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Z E G => U.U.1)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨V,hxV,t,g,ht,hg,hEt,hGg⟩ := hLocal x
  obtain ⟨U,hUV,hxU,hUa,hFree⟩ :=
    SmoothAffineFormBasis.exists_affineFree_differentials_within Z (V.1 ⊓ W) x ⟨hxV,hx⟩
  let U₀ : Z.left.affineOpens := ⟨U,hUa⟩
  let hUV' : U ≤ V.1 := hUV.trans inf_le_left
  let t' := Z.left.presheaf.map (homOfLE hUV').op t
  let g' := Z.left.presheaf.map (homOfLE hUV').op g
  obtain ⟨ht',hEt'⟩ := regularPrincipal_restrict_affine Z E (U := U₀) hUV' t ht hEt
  obtain ⟨hg',hGg'⟩ := regularPrincipal_restrict_affine Z G (U := U₀) hUV' g hg hGg
  let : Algebra.Smooth ℂ (R Z U) := affineFromSpec_ringSmooth Z hUa
  exact ⟨U,⟨⟨U₀,t',g',ht',hg',hEt',hGg',hFree,inferInstance⟩,rfl⟩,hxU,hUV.trans inf_le_right⟩

variable (hE : H Z E) (hT : H Z (G*E)) (q : ℕ)

private def AdditionalDivisorChart.inclusion (U : AdditionalDivisorChart Z E G) :
    (L Z E hE q).val.obj (op U.U.1) ⟶ (L Z (G*E) hT q).val.obj (op U.U.1) :=
  ModuleCat.ofHom ((U.total.sections hT q).toLinearMap.comp
    ((logNumeratorAdditionalDivisor q U.g U.t).comp (U.base.sections hE q).symm.toLinearMap))

private theorem AdditionalDivisorChart.inclusion_apply (U : AdditionalDivisorChart Z E G)
    (w : logNumeratorLattice (K := ℂ) q U.t) :
    U.inclusion hE hT q (U.base.sections hE q w) =
      U.total.sections hT q (logNumeratorAdditionalDivisor q U.g U.t w) := by
  change (U.total.sections hT q)
    (logNumeratorAdditionalDivisor q U.g U.t ((U.base.sections hE q).symm ((U.base.sections hE q) w))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem AdditionalDivisorChart.inclusion_restrict
    (U V : AdditionalDivisorChart Z E G) (hVU : V.U.1 ≤ U.U.1)
    (x : (L Z E hE q).val.obj (op U.U.1)) :
    V.inclusion hE hT q ((L Z E hE q).val.map (homOfLE hVU).op x) =
      (L Z (G*E) hT q).val.map (homOfLE hVU).op (U.inclusion hE hT q x) := by
  let f := (homOfLE hVU).op
  let : Algebra (R Z U.U.1) (R Z V.U.1) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z U.U.1) (R Z V.U.1) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  obtain ⟨w,rfl⟩ := (U.base.sections hE q).surjective x
  obtain ⟨u,hu⟩ := U.base.transition V.base hVU
  obtain ⟨v,hv⟩ := exists_scaled_logNumerator q u hu
    (logNumeratorRestriction (K := ℂ) (B := R Z V.U.1) q U.t w)
  obtain ⟨_,hG₁⟩ := regularPrincipal_restrict_affine Z G (U := V.U) hVU U.g U.g_regular U.g_principal
  obtain ⟨r,hr⟩ := unit_mul_of_equal_regularPrincipal V.g_regular (hG₁.symm.trans V.g_principal)
  have hrg : sectionRestriction Z f U.g = (r : R Z V.U.1) * V.g := hr
  have ht : sectionRestriction Z f U.t = (u : R Z V.U.1) * V.t := hu
  have hProduct : sectionRestriction Z f (U.g*U.t) = ((r*u : (R Z V.U.1)ˣ) : R Z V.U.1)*(V.g*V.t) := by
    rw [map_mul,hrg,ht,Units.val_mul]
    ring
  have hE' : (L Z E hE q).val.map f (U.base.sections hE q w) = V.base.sections hE q v :=
    cartierLogAffineSectionFromNumerator_restrict Z E.subschemeι q U.U V.U hVU U.t V.t u
      U.base.conormal_principal U.t_regular V.base.conormal_principal V.t_regular hE ht w v hv
  rw [hE', V.inclusion_apply hE hT q, U.inclusion_apply hE hT q]
  symm
  apply cartierLogAffineSectionFromNumerator_restrict Z (G*E).subschemeι q U.U V.U hVU
    (U.g*U.t) (V.g*V.t) (r*u) U.total.conormal_principal (U.g_regular.mul U.t_regular)
    V.total.conormal_principal (V.g_regular.mul V.t_regular) hT hProduct
  change coefficientExteriorMap ℂ (R Z U.U.1) (R Z V.U.1) q (U.g • w.val) =
    ((r*u : (R Z V.U.1)ˣ) : R Z V.U.1) • (V.g • v.val)
  change coefficientExteriorMap ℂ (R Z U.U.1) (R Z V.U.1) q w.val = (u : R Z V.U.1) • v.val at hv
  rw [map_smul, ← algebraMap_smul (R Z V.U.1), hv]
  change (sectionRestriction Z f U.g) • ((u : R Z V.U.1) • v.val) =
    ((r*u : (R Z V.U.1)ˣ) : R Z V.U.1) • (V.g • v.val)
  rw [hrg,Units.val_mul,smul_smul,smul_smul]
  congr 1
  ring

def cartierLogAdditionalDivisorInclusion
    (hBasis : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Z E G => U.U.1))) :
    L Z E hE q ⟶ L Z (G*E) hT q :=
  ModuleSheafBasisGluing.glue (fun U : AdditionalDivisorChart Z E G => U.U.1)
    hBasis (L Z E hE q) (L Z (G*E) hT q) (AdditionalDivisorChart.inclusion hE hT q)
    (fun U V h => U.inclusion_restrict hE hT q V h)

theorem cartierLogAdditionalDivisorInclusion_app
    (hBasis : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Z E G => U.U.1)))
    (U : AdditionalDivisorChart Z E G) (w : logNumeratorLattice (K := ℂ) q U.t) :
    (cartierLogAdditionalDivisorInclusion hE hT q hBasis).val.app (op U.U.1) (U.base.sections hE q w) =
      U.total.sections hT q (logNumeratorAdditionalDivisor q U.g U.t w) := by
  exact (ModuleSheafBasisGluing.glue_app _ hBasis _ _ _ _ U _).trans (U.inclusion_apply hE hT q w)

/-- The inclusion commutes with the intrinsic exterior differential. -/
theorem cartierLogAdditionalDivisorInclusion_comm
    (hBasis : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Z E G => U.U.1)))
    (hE₀ : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z E => U.U.1)))
    (hT₀ : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z (G*E) => U.U.1))) :
    (SheafOfModules.toSheaf Z.left.ringCatSheaf).map (cartierLogAdditionalDivisorInclusion hE hT q hBasis) ≫
        cartierLogDifferentialOnBasis hT q hT₀ =
      cartierLogDifferentialOnBasis hE q hE₀ ≫
        (SheafOfModules.toSheaf Z.left.ringCatSheaf).map (cartierLogAdditionalDivisorInclusion hE hT (q+1) hBasis) := by
  let F := SheafOfModules.toSheaf Z.left.ringCatSheaf
  let P := F.obj (L Z E hE q)
  let Q := F.obj (L Z (G*E) hT (q+1))
  apply InducedCategory.hom_ext
  apply TopCat.Sheaf.hom_ext P.obj Q hBasis
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨w,rfl⟩ := (U.base.sections hE q).surjective x
  let f := cartierLogAdditionalDivisorInclusion hE hT q hBasis
  let f' := cartierLogAdditionalDivisorInclusion hE hT (q+1) hBasis
  let d := cartierLogDifferentialOnBasis hE q hE₀
  let d' := cartierLogDifferentialOnBasis hT q hT₀
  change d'.hom.app (op U.U.1) (f.val.app (op U.U.1) (U.base.sections hE q w)) =
    f'.val.app (op U.U.1) (d.hom.app (op U.U.1) (U.base.sections hE q w))
  rw [show f.val.app (op U.U.1) (U.base.sections hE q w) =
    U.total.sections hT q (logNumeratorAdditionalDivisor q U.g U.t w)
      from cartierLogAdditionalDivisorInclusion_app hE hT q hBasis U w]
  rw [show d'.hom.app (op U.U.1) (U.total.sections hT q (logNumeratorAdditionalDivisor q U.g U.t w)) = _
      from cartierLogDifferentialOnBasis_app hT q hT₀ U.total _,
    show d.hom.app (op U.U.1) (U.base.sections hE q w) = _
      from cartierLogDifferentialOnBasis_app hE q hE₀ U.base w]
  let dw := nativeLogDifferential U.base.frame q U.base.t U.base.regular w
  refine Eq.trans ?_ (cartierLogAdditionalDivisorInclusion_app hE hT (q+1) hBasis U dw).symm
  apply congrArg (U.total.sections hT (q+1))
  exact (nativeLogDifferential_basis_independent U.total.frame U.base.frame q _
    U.total.regular _).trans (logNumeratorAdditionalDivisor_differential U.base.frame q U.g U.t
      U.g_regular U.t_regular w)

#print axioms cartierLogAdditionalDivisorInclusion
#print axioms cartierLogAdditionalDivisorInclusion_app
#print axioms cartierLogAdditionalDivisorInclusion_comm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
