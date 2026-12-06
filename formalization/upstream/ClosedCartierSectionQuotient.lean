import MumfordUpstream.AlgebraicConormalModuleSheaf
import MumfordUpstream.SchemeImageRegularPrincipal
import Mumford.CubicLogResidueOverlap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The strict closed pushforward is evaluated on the quotient of the
actual ambient affine section ring by its Cartier generator. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

attribute [local instance] sectionAlgebra

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left)

private abbrev D₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev R (U : Y.left.Opens) := Γ(Y.left,U)
private abbrev S (U : Y.left.Opens) := Γ((D₀ Y i).left,i ⁻¹ᵁ U)

/-- Pullback to the actual divisor on sections is a complex algebra map. -/
def closedSectionAlgebraMap (U : Y.left.Opens) : R Y U →ₐ[ℂ] S Y i U where
  __ := (i.app U).hom
  commutes' x := by
    have he := Scheme.Hom.appLE_comp_appLE i Y.hom ⊤ U (i ⁻¹ᵁ U) (by simp) le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at he
    change (Y.hom.appLE ⊤ U (by simp) ≫ i.app U)
      ((Scheme.ΓSpecIso (.of ℂ)).inv x) = (i ≫ Y.hom).appLE ⊤ (i ⁻¹ᵁ U) (by simp)
        ((Scheme.ΓSpecIso (.of ℂ)).inv x)
    rw [he]

theorem closedSectionAlgebraMap_restrict {U V : Y.left.Opens} (h : V ≤ U) (w : R Y U) :
    sectionRestriction (D₀ Y i) (homOfLE (TopologicalSpace.Opens.map i.base |>.monotone h)).op
      (closedSectionAlgebraMap Y i U w) =
    closedSectionAlgebraMap Y i V (sectionRestriction Y (homOfLE h).op w) := by
  exact (ConcreteCategory.congr_hom (i.naturality (homOfLE h).op) w).symm

/-- The quotient presentation in the actual affine section ring, with
the canonical normalization of the quotient map. -/
def closedCartierSectionEquiv [IsClosedImmersion i] (U : Y.left.affineOpens) (g : R Y U.1)
    (hg : conormalIdeal Y i (op U.1) = Ideal.span {g}) :
    hypersurfaceRing g ≃ₐ[ℂ] S Y i U.1 :=
  (Ideal.quotientEquivAlgOfEq ℂ hg.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := closedSectionAlgebraMap Y i U.1) (i.app_surjective U.1 U.2))

theorem closedCartierSectionEquiv_mk [IsClosedImmersion i] (U : Y.left.affineOpens) (g : R Y U.1)
    (hg : conormalIdeal Y i (op U.1) = Ideal.span {g}) (z : R Y U.1) :
    closedCartierSectionEquiv Y i U g hg (Ideal.Quotient.mk (Ideal.span {g}) z) =
      closedSectionAlgebraMap Y i U.1 z :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (i.app_surjective U.1 U.2) z

/-- An actual closed preimage of an affine open is the pullback of its
spectrum chart along the divisor. -/
theorem closedAffineOpen_isPullback [IsClosedImmersion i] (U : Y.left.affineOpens) :
    IsPullback (Spec.map (i.app U.1)) (U.2.preimage i).fromSpec U.2.fromSpec i := by
  have h := U.2.SpecMap_appLE_fromSpec i (U.2.preimage i) le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact IsOpenImmersion.isPullback _ _ _ _ h.symm
    (by rw [U.2.opensRange_fromSpec,(U.2.preimage i).opensRange_fromSpec])

/-- The induced boundary on the strict divisor is cut out by the literal
image of its generator under the map on actual affine sections. -/
theorem closedAffineOpen_ideal_comap [IsClosedImmersion i] (I : Y.left.IdealSheafData)
    (U : Y.left.affineOpens) :
    (I.comap i).ideal ⟨i ⁻¹ᵁ U.1,U.2.preimage i⟩ = (I.ideal U).map (closedSectionAlgebraMap Y i U.1).toRingHom := by
  rw [pullbackIdeal_preimage_affine I i U _ le_rfl, Scheme.Hom.appLE_eq_app]
  rfl

/-- The literal affine restriction on the strict divisor is the map of
coordinate quotients, including a unit change of the local equation. -/
theorem closedCartierSectionEquiv_restrict [IsClosedImmersion i]
    (U V : Y.left.affineOpens) (hVU : V.1 ≤ U.1) (g : R Y U.1) (t : R Y V.1)
    (hg : conormalIdeal Y i (op U.1) = Ideal.span {g})
    (ht : conormalIdeal Y i (op V.1) = Ideal.span {t})
    (u : (R Y V.1)ˣ) (he : t = (u : R Y V.1) * sectionRestriction Y (homOfLE hVU).op g)
    (z : hypersurfaceRing g) :
    let σ := sectionRestriction Y (homOfLE hVU).op
    letI : Algebra (R Y U.1) (R Y V.1) := σ.toRingHom.toAlgebra
    let τ := sectionRestriction (D₀ Y i) (homOfLE (TopologicalSpace.Opens.map i.base |>.monotone hVU)).op
    letI := hypersurfaceOverlapAlgebra (A := R Y U.1) (B := R Y V.1) g u
    τ (closedCartierSectionEquiv Y i U g hg z) =
      closedCartierSectionEquiv Y i V t ht
        ((Ideal.quotientEquivAlgOfEq ℂ (congrArg (fun r : R Y V.1 => Ideal.span {r}) he.symm))
          (algebraMap (hypersurfaceRing g) (hypersurfaceRing ((u : R Y V.1)*algebraMap (R Y U.1) (R Y V.1) g)) z)) := by
  dsimp only
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [closedCartierSectionEquiv_mk]
  change sectionRestriction (D₀ Y i) (homOfLE (TopologicalSpace.Opens.map i.base |>.monotone hVU)).op
    (closedSectionAlgebraMap Y i U.1 r) = closedCartierSectionEquiv Y i V t ht
      (Ideal.Quotient.mk (Ideal.span {t}) (sectionRestriction Y (homOfLE hVU).op r))
  rw [closedCartierSectionEquiv_mk]
  exact closedSectionAlgebraMap_restrict Y i hVU r

#print axioms closedSectionAlgebraMap_restrict
#print axioms closedCartierSectionEquiv_mk
#print axioms closedAffineOpen_ideal_comap
#print axioms closedCartierSectionEquiv_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
