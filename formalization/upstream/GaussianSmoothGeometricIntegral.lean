import MumfordUpstream.GaussianTateHilbertMultisections
import MumfordUpstream.GaussianPrincipalParameterPoints
import MumfordUpstream.CurveRationalFibreIntegrality
import OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.SchemeSmooth
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! Geometric integrality on the smooth principal parameter open of
the compact Gaussian family. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveRationalFibreIntegrality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings.LocalRings
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.SchemeSmooth.Construction.SchemeSmoothReduced
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- Connected-component constancy for smooth proper morphisms
(Stacks, Tags 0E0N and 0363). Over a connected base it suffices to
check connectedness on one fibre over an algebraically closed field. -/
def SmoothProperGeometricConnectedness : Prop :=
  ∀ (X S : Scheme.{0}) (f : X ⟶ S), Smooth f → IsProper f →
    ConnectedSpace S → ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S), ConnectedSpace (pullback f s : Scheme.{0}) → GeometricallyConnected f

private abbrev A (g : ℂ[X]) := affineSchemeOver ℂ (Localization.Away g)
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

private def principalParameterRangeIso (g : ℂ[X]) : (A g).left ≅ (S g).toScheme :=
  IsOpenImmersion.isoOfRangeEq (gaussianPrincipalParameterOpen g) (S g).ι (by
    change Set.range (gaussianPrincipalParameterOpen g) = _
    rw [← Scheme.Hom.coe_opensRange (S g).ι, (S g).opensRange_ι]
    rfl)

/-- The compact family on the principal open has integral fibres over each
complex parameter. Its checked smooth fibre models supply the isomorphisms. -/
abbrev GaussianIntegralPrincipalFibres {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (g : ℂ[X]) :=
  IntegralRationalFibres (Y.parameter.left ∣_ S g) ((S g).ι ≫ compactPeriodParameterLine.hom)

theorem gaussianIntegralPrincipalFibres_of_smoothFibreModels
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    (hFibre : ∀ c : ℂ, g.eval c ≠ 0 → Nonempty (GaussianSmoothFibre Y c)) :
    GaussianIntegralPrincipalFibres Y g := by
  refine ⟨fun x hx => ?_⟩
  let e := principalParameterRangeIso g
  have he : e.hom ≫ (S g).ι = gaussianPrincipalParameterOpen g :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have heOver : e.inv ≫ (A g).hom = (S g).ι ≫ compactPeriodParameterLine.hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, he]
    exact (gaussianPrincipalParameterOpenOver g).w.symm
  let a : schemeComplexPoints (A g) := Over.homMk (x ≫ e.inv) (by
    rw [Category.assoc, heOver]
    exact hx)
  let c := gaussianPrincipalParameterHomeomorph g a
  have hPoint : x ≫ (S g).ι = (finiteParameterPoint c.1).left := by
    have h := congrArg Over.Hom.left (gaussianPrincipalParameterHomeomorph_over g a)
    change (x ≫ e.inv) ≫ gaussianPrincipalParameterOpen g = _ at h
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc] at h
    exact h
  obtain ⟨F⟩ := hFibre c.1 c.2
  let f := Y.parameter.left
  let h := (((IsPullback.of_hasPullback (f ∣_ S g) x).flip).paste_vert
    (isPullback_morphismRestrict f (S g))).flip
  let eF := (hPoint ▸ h).isoPullback ≪≫ F.iso.symm
  let : IsIntegral F.F.carrier := F.F.property
  let : Nonempty (pullback (f ∣_ S g) x : Scheme.{0}) :=
    ⟨eF.inv (Classical.choice (inferInstanceAs (Nonempty F.F.carrier)))⟩
  exact isIntegral_of_isOpenImmersion eF.hom

theorem gaussianSmoothPrincipalRestriction_geometricallyIntegral_of_fibre
    (constancy : SmoothProperGeometricConnectedness)
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    (hSm : Smooth (Y.parameter.left ∣_ S g)) (c : ℂ) (hc : g.eval c ≠ 0)
    (M : GaussianSmoothFibre Y c) :
    GeometricallyIntegral (Y.parameter.left ∣_ S g) := by
  have hg : g ≠ 0 := fun h => hc (by simp only [h, Polynomial.eval_zero])
  let e := principalParameterRangeIso g
  let s := (gaussianPrincipalParameterHomeomorph g).symm ⟨c,hc⟩
  let t : Spec (.of ℂ) ⟶ (S g).toScheme := s.left ≫ e.hom
  have hs : t ≫ (S g).ι = (finiteParameterPoint c).left := by
    have he : e.hom ≫ (S g).ι = gaussianPrincipalParameterOpen g :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    change (s.left ≫ e.hom) ≫ (S g).ι = _
    rw [Category.assoc, he]
    have h := gaussianPrincipalParameterHomeomorph_over g s
    rw [show gaussianPrincipalParameterHomeomorph g s = ⟨c,hc⟩ from
      (gaussianPrincipalParameterHomeomorph g).apply_symm_apply _] at h
    exact congrArg Over.Hom.left h
  let f := Y.parameter.left
  let hSq := (((IsPullback.of_hasPullback (f ∣_ S g) t).flip).paste_vert
    (isPullback_morphismRestrict f (S g))).flip
  have hSq' := hs ▸ hSq
  have hI : IsIntegral (pullback (f ∣_ S g) t) := by
    let j := M.iso
    let : IsIntegral M.F.carrier := M.F.property
    let x : M.F.carrier := Classical.choice inferInstance
    let : Nonempty (pullback f (finiteParameterPoint c).left : Scheme.{0}) := ⟨j.hom x⟩
    let : IsIntegral (pullback f (finiteParameterPoint c).left) :=
      isIntegral_of_isOpenImmersion j.inv
    let : Nonempty (pullback (f ∣_ S g) t : Scheme.{0}) := ⟨hSq'.isoPullback.inv (j.hom x)⟩
    exact isIntegral_of_isOpenImmersion hSq'.isoPullback.hom
  let B := compactPeriodParameterLine
  let : IsSeparated B.hom := inferInstanceAs
    (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let : IsProper Y.W.toOver.hom := Y.W.presentation.projective.isProper
  let : IsProper (f ≫ B.hom) := Y.parameter.w.symm ▸ inferInstance
  let : IsProper f := IsProper.of_comp f B.hom
  have hP : IsProper (f ∣_ S g) :=
    MorphismProperty.of_isPullback (P := @IsProper) (isPullback_morphismRestrict f (S g)).flip inferInstance
  have hConnected : ConnectedSpace (S g).toScheme := by
    let : IsDomain (Localization.Away g) := Localization.Away.isDomain hg
    let : IsIntegral (A g).left := inferInstanceAs (IsIntegral (Spec (.of (Localization.Away g))))
    let : Nonempty (S g).toScheme := ⟨t (⊥ : PrimeSpectrum ℂ)⟩
    let : IsIntegral (S g).toScheme := isIntegral_of_isOpenImmersion e.inv
    infer_instance
  let : Smooth (f ∣_ S g) := hSm
  let : IsProper (f ∣_ S g) := hP
  let : IsIntegral (pullback (f ∣_ S g) t) := hI
  let : GeometricallyConnected (f ∣_ S g) :=
    constancy _ _ (f ∣_ S g) hSm hP hConnected ℂ t inferInstance
  let : GeometricallyReduced (f ∣_ S g) := geometricallyReduced_of_smooth _
  let : GeometricallyIrreducible (f ∣_ S g) := geometricallyIrreducible_of_smooth_proper_connected _
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

theorem gaussianSmoothPrincipalRestriction_geometricallyIntegral
    (constancy : SmoothProperGeometricConnectedness)
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
    (hSm : Smooth (Y.parameter.left ∣_ S g))
    (hFibre : ∀ c : ℂ, g.eval c ≠ 0 → Nonempty (GaussianSmoothFibre Y c)) :
    GeometricallyIntegral (Y.parameter.left ∣_ S g) := by
  obtain ⟨c,hc⟩ := (finite_gaussianPrincipalParameterExcluded g hg).exists_notMem
  obtain ⟨M⟩ := hFibre c hc
  exact gaussianSmoothPrincipalRestriction_geometricallyIntegral_of_fibre constancy Y g hSm c hc M

/-- Geometric integrality persists under passage to a smaller base open. -/
theorem geometricallyIntegral_restrict_le {X T : Scheme} (f : X ⟶ T) {U V : T.Opens}
    (h : U ≤ V) (hI : GeometricallyIntegral (f ∣_ V)) : GeometricallyIntegral (f ∣_ U) := by
  let W := V.ι ⁻¹ᵁ U
  have he : V.ι ''ᵁ W = U := by
    change V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_eq_right.mpr h]
  apply (MorphismProperty.arrow_mk_iso_iff (P := @GeometricallyIntegral)
    (morphismRestrictRestrict f V W ≪≫ morphismRestrictEq f he)).mp
  exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    (isPullback_morphismRestrict (f ∣_ V) W).flip hI

#print axioms gaussianSmoothPrincipalRestriction_geometricallyIntegral_of_fibre
#print axioms gaussianIntegralPrincipalFibres_of_smoothFibreModels
#print axioms gaussianSmoothPrincipalRestriction_geometricallyIntegral
#print axioms geometricallyIntegral_restrict_le

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
