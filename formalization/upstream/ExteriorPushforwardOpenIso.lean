import MumfordUpstream.ExteriorPushforwardChart
import MumfordUpstream.ModuleOpenMapIso
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames

/-! The native exterior pullback is invertible on the unchanged open
of a proper modification of smooth schemes. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem morphismRestrict_isIso_of_le {A B : Scheme.{0}} (f : A ⟶ B) {U V : B.Opens}
    (hUV : U ≤ V) [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  let W := V.ι ⁻¹ᵁ U
  have he : V.ι ''ᵁ W = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hUV]
  exact (MorphismProperty.arrow_mk_iso_iff (P := MorphismProperty.isomorphisms Scheme.{0})
    (morphismRestrictRestrict f V W ≪≫ morphismRestrictEq f he)).mp
      (inferInstanceAs (IsIso ((f ∣_ V) ∣_ W)))

private theorem nativeExteriorSection_of_standardSmooth {X : Over complexBase} (U : X.left.Opens)
    [IsAffine (Open.AffineIsoEvaluation.openOver X U).left]
    [Algebra.IsStandardSmooth ℂ (Affine.ExteriorRestrictions.globalCoordinateAlgebra
      (Open.AffineIsoEvaluation.openOver X U))] (q : ℕ) :
    Function.Bijective (CubicProjectiveExteriorSections.nativeExteriorSection X q U) := by
  classical
  let A := Affine.ExteriorRestrictions.globalCoordinateAlgebra (Open.AffineIsoEvaluation.openOver X U)
  let b := Module.Free.chooseBasis A Ω[A⁄ℂ]
  let : LinearOrder (Module.Free.ChooseBasisIndex A Ω[A⁄ℂ]) := linearOrderOfSTO WellOrderingRel
  exact nativeExteriorSection_of_affineOpen_basis_bijective q U b

/-- The literal exterior pullback to the actual direct image becomes
an isomorphism on any open of the target where the geometric map is an isomorphism. -/
theorem exteriorModuleSheafToPushforward_restrict_isIso {X Y : Over complexBase}
    [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [QuasiCompact f.left] [IsSeparated f.left]
    (V : Y.left.Opens) [IsIso (f.left ∣_ V)] (q : ℕ) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map (exteriorModuleSheafToPushforward f q)) := by
  let M := exteriorModuleSheaf Y q
  let N := exteriorModuleSheaf X q
  let : M.IsQuasicoherent := Smooth.ExteriorFrames.smooth_exteriorFormsModuleSheaf_quasicoherent Y q
  let : N.IsQuasicoherent := Smooth.ExteriorFrames.smooth_exteriorFormsModuleSheaf_quasicoherent X q
  let : ((Scheme.Modules.pushforward f.left).obj N).IsQuasicoherent :=
    quasiCompact_separated_directImage_quasicoherent f.left N
  apply moduleMap_restrict_isIso_of_affine_neighborhoods
  intro x
  obtain ⟨U, hUV, hx, hA, hSm⟩ := StandardSmoothBasis.exists_standardSmooth_openOver_le Y V x
  let U' := f.left ⁻¹ᵁ U
  let : IsIso (f.left ∣_ U) := morphismRestrict_isIso_of_le f.left hUV
  let : IsIso (f.left.app U) := app_isIso_of_morphismRestrict_isIso f.left U
  let : IsAffine (Open.AffineIsoEvaluation.openOver Y U).left := hA
  let : IsAffine U.toScheme := hA
  let : IsAffine (Open.AffineIsoEvaluation.openOver X U').left := IsAffine.of_isIso (f.left ∣_ U)
  let : Algebra.IsStandardSmooth ℂ (Affine.ExteriorRestrictions.globalCoordinateAlgebra
    (Open.AffineIsoEvaluation.openOver Y U)) := hSm
  let e := AlgEquiv.ofBijective (sectionPullback f U)
    (ConcreteCategory.bijective_of_isIso (f.left.app U))
  let eq := (StandardSmoothBasis.openSectionTopAlgEquiv Y U).symm.trans
    (e.trans (StandardSmoothBasis.openSectionTopAlgEquiv X U'))
  let : Algebra.IsStandardSmooth ℂ (Affine.ExteriorRestrictions.globalCoordinateAlgebra
    (Open.AffineIsoEvaluation.openOver X U')) := Algebra.IsStandardSmooth.of_algEquiv eq
  exact ⟨U, hUV, hx, hA, exteriorModuleSheafToPushforward_app_bijective_of_chart q f U
    (nativeExteriorSection_of_standardSmooth U q) (nativeExteriorSection_of_standardSmooth U' q)⟩

#print axioms exteriorModuleSheafToPushforward_restrict_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
