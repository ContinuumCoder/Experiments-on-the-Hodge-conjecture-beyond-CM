import MumfordUpstream.AffineCartierConormalUnitComparison
import MumfordUpstream.AffineOpenSchemeIdealCoordinates
import MumfordUpstream.ConormalKernelSheafPullbackFrame
import MumfordUpstream.CubicAlgebraicDivisorOverlap

/-! The conormal frame computes all sections on each regular
principal affine open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Mumford.Cubic CubicAlgebraicDivisorOverlap
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

attribute [local instance] sectionAlgebra

/-- The kernel comparison on principal affine opens applies to the
open as embedded in the original scheme. -/
theorem conormalKernelSheafFrame_bijective (Z : Over complexBase) {D : Scheme.{0}}
    (c : D ⟶ Z.left) [IsClosedImmersion c] (U : Z.left.affineOpens)
    (q : ℕ) (t : Γ(Z.left,U.1))
    (hI : conormalIdeal Z c (op U.1) = Ideal.span {t}) (ht : IsRegular t)
    [Module.Free Γ(Z.left,U.1) Ω[Γ(Z.left,U.1)⁄ℂ]] :
    Function.Bijective (conormalKernelSheafFrame Z c q U.1 t hI ht) := by
  let A := Γ(Z.left,U.1)
  let f := U.2.fromSpec
  let : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion U.2.fromSpec)
  let e := affineDivisorSchemeInclusion A t
  let : IsClosedImmersion e := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let p := pullback.fst f c
  have hGen : c.ker.ideal U = Ideal.span {t} := (Scheme.Hom.ker_apply c U).trans hI
  have hP : e.ker = p.ker := by
    have hp : c.ker.comap f = e.ker := by
      rw [ideal_comap_fromSpec_eq_affineQuotient U c.ker, hGen]
      rfl
    change e.ker = (pullback.fst f c).ker
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    exact hp.symm
  let F := closedImmersionsIso_of_sameKernel e p hP
  have hF : F.hom ≫ p = e := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  let g := F.hom ≫ pullback.snd f c
  have H : IsPullback e g f c := by
    refine (IsPullback.of_hasPullback f c).of_iso F.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · change p ≫ 𝟙 _ = F.inv ≫ e
      rw [Category.comp_id, ← hF, F.inv_hom_id_assoc]
    · change pullback.snd f c ≫ 𝟙 _ = F.inv ≫ F.hom ≫ pullback.snd f c
      rw [Category.comp_id, F.inv_hom_id_assoc]
    · simp
    · simp
  have hBase : f ≫ Z.hom = (affineComplexScheme A).hom :=
    (specSectionScalarMap_fromSpec Z.hom U.1 U.2).symm
  have hb := conormalKernelUnit_bijective_of_affineCartierChart Z c f t ht hBase g H q
  have hU : f ''ᵁ (⊤ : (Spec (.of A)).Opens) = U.1 :=
    (Scheme.Hom.image_top_eq_opensRange f).trans U.2.opensRange_fromSpec
  change Function.Bijective (((PresheafOfModules.sheafificationAdjunction
    (𝟙 Z.left.ringCatSheaf.obj)).unit.app (kernel (conormalWedgePresheaf Z c q))).app (op U.1) ∘
      conormalKernelSectionEquiv Z c q (op U.1) t hI ht)
  rw [hU] at hb
  exact hb.comp (conormalKernelSectionEquiv Z c q (op U.1) t hI ht).bijective

#print axioms conormalKernelSheafFrame_bijective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
