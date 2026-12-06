import MumfordUpstream.ConormalKernelPullbackFrame
import MumfordUpstream.AffineOpenSchemeIdealCoordinates
import MumfordUpstream.AffineRegularPrincipalDescent
import Mumford.RegularPrincipalIdealDescent
import OAI.AlgebraicGeometry.Comparison.Betti.StandardSmoothBasis

/-! Étale pullback of the actual conormal kernel over a smooth
complex scheme, using regular principal affine charts. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8000

attribute [local instance] sectionAlgebra

/-- The étale coordinate homomorphism preserves the regular
principal equation of the closed subscheme in the Cartesian square. -/
theorem etaleCartierChart_pullbackPrincipal {X Y : Over complexBase} {E E' : Scheme.{0}}
    (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
    [IsClosedImmersion c] [IsClosedImmersion d] [Etale f.left] (H : IsPullback d g f.left c)
    (U : Y.left.affineOpens) (V : X.left.affineOpens) (hV : V.1 ≤ f.left ⁻¹ᵁ U.1)
    (t : Γ(Y.left,U.1)) (ht : IsRegular t) (htI : conormalIdeal Y c (op U.1) = Ideal.span {t}) :
    (conormalChartCoefficient f hV).toRingHom.Etale ∧
      IsRegular (conormalChartCoefficient f hV t) ∧
      conormalIdeal X d (op V.1) = Ideal.span {conormalChartCoefficient f hV t} := by
  let A := Γ(Y.left,U.1)
  let B := Γ(X.left,V.1)
  let u := conormalChartCoefficient f hV
  let i := U.2.fromSpec
  let e := V.2.fromSpec
  let j := Spec.map (f.left.appLE U.1 V.1 hV)
  let : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion U.2.fromSpec)
  let : IsOpenImmersion e := inferInstanceAs (IsOpenImmersion V.2.fromSpec)
  let hSq : e ≫ f.left = j ≫ i := (U.2.SpecMap_appLE_fromSpec f.left V.2 hV).symm
  let : Etale (j ≫ i) := hSq ▸ inferInstanceAs (Etale (e ≫ f.left))
  have hj : Etale j := Etale.of_comp j i
  have hu : u.toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := f.left.appLE U.1 V.1 hV)).mp hj
  let : Algebra A B := u.toRingHom.toAlgebra
  let : Algebra.Etale A B := hu.toAlgebra
  have hReg : IsRegular (u t) := Mumford.isRegular_algebraMap_of_flat (A := A) (B := B) ht
  have hKer : c.ker.comap f.left = d.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion c f.left,
      ← H.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso]
  have hGen : c.ker.ideal U = Ideal.span {t} := (Scheme.Hom.ker_apply c U).trans htI
  have hC : c.ker.comap i = (affineDivisorSchemeInclusion A t).ker := by
    rw [ideal_comap_fromSpec_eq_affineQuotient U c.ker, hGen]
    rfl
  have hPull : d.ker.comap e = (affineDivisorSchemeInclusion B (u t)).ker := by
    rw [← hKer, ← Scheme.IdealSheafData.comap_comp, hSq, Scheme.IdealSheafData.comap_comp, hC]
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))).ker.comap
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) = _
    rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
    rfl
  have hGenV : d.ker.ideal V = Ideal.span {u t} := by
    apply affineQuotientIdeal_injective
    exact (ideal_comap_fromSpec_eq_affineQuotient V d.ker).symm.trans hPull
  exact ⟨hu, hReg, (Scheme.Hom.ker_apply d V).symm.trans hGenV⟩

/-- The regular principal affine cover of a Cartier divisor can be
refined to charts with a free module of differentials. -/
theorem cartierCover_freeDifferentials (Z : Over complexBase) {E : Scheme.{0}}
    (c : E ⟶ Z.left) [IsClosedImmersion c] [Smooth Z.hom]
    (hc : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c) (x : Z.left) :
    ∃ (U : Z.left.affineOpens) (t : Γ(Z.left,U.1)), x ∈ U.1 ∧
      IsRegular t ∧ conormalIdeal Z c (op U.1) = Ideal.span {t} ∧
      Module.Free Γ(Z.left,U.1) Ω[Γ(Z.left,U.1)⁄ℂ] := by
  obtain ⟨U,hU,t,ht,hI⟩ := hc x
  obtain ⟨W,hWU,hx,hW,hStd⟩ := StandardSmoothBasis.exists_standardSmooth_openOver_le Z U.1 ⟨x,hU⟩
  let V : Z.left.affineOpens := ⟨W,hW⟩
  let f : Z ⟶ Z := 𝟙 Z
  let : Etale f.left := inferInstanceAs (Etale (𝟙 Z.left))
  have H : IsPullback c (𝟙 E) f.left c := IsPullback.of_id_snd
  have hJ : conormalIdeal Z c (op U.1) = Ideal.span {t} := hI
  have hLe : V.1 ≤ f.left ⁻¹ᵁ U.1 := hWU
  obtain ⟨_,hReg,hJ'⟩ := etaleCartierChart_pullbackPrincipal c c f (𝟙 E) H U V hLe t ht hJ
  let A := Γ(Z.left,V.1)
  let : Algebra.IsStandardSmooth ℂ
      (Affine.ExteriorRestrictions.globalCoordinateAlgebra (Open.AffineIsoEvaluation.openOver Z V.1)) := hStd
  let : Algebra.IsStandardSmooth ℂ A :=
    Algebra.IsStandardSmooth.of_algEquiv (StandardSmoothBasis.openSectionTopAlgEquiv Z V.1).symm
  let hFree : Module.Free A Ω[A⁄ℂ] := inferInstance
  exact ⟨V,conormalChartCoefficient f hLe t,hx,hReg,hJ',hFree⟩

#print axioms etaleCartierChart_pullbackPrincipal
#print axioms cartierCover_freeDifferentials

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
