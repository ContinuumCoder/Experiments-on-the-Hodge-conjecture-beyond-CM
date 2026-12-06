import MumfordUpstream.RelativeNormalizationCompareSections
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Normalization.Scheme
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Smooth.Normal
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.NormalSectionsIn

/-! Normalizing in a smooth source agrees with normalizing in its function field. -/

namespace MumfordUpstream.FiniteCoverCompactification

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Normalization.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

theorem normalizationViaGenericSource_isIso {k : Type} [Field k] {T Y : Scheme.{0}}
    [IsIntegral T] (sT : T ⟶ Spec (.of k)) [Smooth sT]
    (f : T ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact (genericMap T ≫ f)] [QuasiSeparated (genericMap T ≫ f)]
    (hη : ∀ U : Y.Opens, Nonempty U → f (genericPoint T) ∈ U) :
    IsIso (normalizationViaSource (genericMap T) f) := by
  let a := genericMap T
  let q := a ≫ f
  let g := normalizationViaSource a f
  let U (y : Y) : Y.Opens := (Y.affineCover.f (Y.affineCover.idx y)).opensRange
  let V (y : Y) : f.normalization.Opens := f.fromNormalization ⁻¹ᵁ U y
  have hv : ⨆ y : Y, V y = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨f.fromNormalization x, Y.affineCover.covers _⟩
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) V hv
  intro y
  let U' := U y
  let V' := V y
  have hU : IsAffineOpen U' := isAffineOpen_opensRange (Y.affineCover.f _)
  have hV : IsAffineOpen V' := hU.preimage f.fromNormalization
  let : Nonempty U' := ⟨⟨y, Y.affineCover.covers y⟩⟩
  let : Nonempty (f ⁻¹ᵁ U') := ⟨⟨genericPoint T, hη U' inferInstance⟩⟩
  have hc :
      letI : Algebra Γ(T, f ⁻¹ᵁ U') Γ(Spec T.functionField, q ⁻¹ᵁ U') :=
        (a.app (f ⁻¹ᵁ U')).hom.toAlgebra
      IsIntegrallyClosedIn Γ(T, f ⁻¹ᵁ U') Γ(Spec T.functionField, q ⁻¹ᵁ U') := by
    let : Algebra Γ(T, f ⁻¹ᵁ U') Γ(Spec T.functionField, q ⁻¹ᵁ U') :=
      (a.app (f ⁻¹ᵁ U')).hom.toAlgebra
    have hC :=
      OAI.AlgebraicGeometry.Quotients.FiniteDescent.NormalSectionsIn.Construction.NormalSections.isIntegrallyClosedIn_functionField
        (OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Smooth.Normal.stalk_integrallyClosed sT)
        (f ⁻¹ᵁ U')
    let e : Γ(Spec T.functionField, q ⁻¹ᵁ U') ≃ₐ[Γ(T, f ⁻¹ᵁ U')] T.functionField :=
      preimageFieldAlgEquiv T (f ⁻¹ᵁ U')
    exact (AlgEquiv.isIntegrallyClosedIn e).mpr hC
  have hi := normalizationViaSource_appLE_isIso a f hU hc
  have heq : g ⁻¹ᵁ V' = q.fromNormalization ⁻¹ᵁ U' := by
    change g ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ U') = _
    rw [← Scheme.Hom.comp_preimage, normalizationViaSource_comp]
  have happ : IsIso (g.app V') := by
    rw [g.app_eq_appLE]
    exact (g.appLE_congr le_rfl rfl heq (fun g => IsIso g)).mpr hi
  exact (isIso_morphismRestrict_iff_isIso_app g hV).mpr happ

#print axioms normalizationViaGenericSource_isIso

end

end MumfordUpstream.FiniteCoverCompactification
