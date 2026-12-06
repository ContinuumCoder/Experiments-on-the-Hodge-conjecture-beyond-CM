import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian
import MumfordUpstream.CubicProjectiveFreeSections

/-! Sections of a module with local finite frames are determined on dense opens. -/

namespace MumfordUpstream.IntegralModuleDenseRestriction

open AlgebraicGeometry CategoryTheory Limits Opposite
open CubicProjectiveFreeSections
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X : Scheme.{0}} [IsReduced X] [IsLocallyNoetherian X]

/-- Regular functions on a reduced scheme are determined on a dense open. -/
theorem sectionRing_restrict_injective (D : X.Opens) (hD : Dense (D : Set X)) (U : X.Opens) :
    Function.Injective (X.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op) := by
  let : IsDominant D.ι := ⟨by simpa [DenseRange] using hD⟩
  let : IsSchemeTheoreticallyDominant D.ι := IsSchemeTheoreticallyDominant.of_isDominant _
  have h := (ConcreteCategory.bijective_of_isIso (IsOpenImmersion.ΓIso D.ι U).hom).injective.comp
    (D.ι.app_injective U)
  rw [← ConcreteCategory.coe_comp, IsOpenImmersion.app_ΓIso_hom] at h
  rw [Scheme.Opens.opensRange_ι] at h
  exact h

private abbrev freeOn (Y : Scheme.{0}) (I : Type) :=
  SheafOfModules.free (R := Y.ringCatSheaf) I

local instance (Y : Scheme.{0}) : HasFiniteBiproducts Y.Modules := Abelian.hasFiniteBiproducts

private theorem freeCoordinates_restrict {Y : Scheme.{0}} {I : Type} [Fintype I]
    {V W : Y.Opens} (h : V ≤ W) (x : Γ(freeOn Y I,W)) (i : I) :
    finiteFreeSectionsLinearEquiv Y V I ((freeOn Y I).val.map (homOfLE h).op x) i =
      Y.presheaf.map (homOfLE h).op (finiteFreeSectionsLinearEquiv Y W I x i) := by
  let M : I → Y.Modules := fun _ => SheafOfModules.unit Y.ringCatSheaf
  let p := CoproductMatrixComponents.finiteCoproductProjection M i
  have hV := AdditiveCoproductMatrix.additiveCoproductIsoPi_hom_apply (sectionEvaluation Y V) M
    ((freeOn Y I).val.map (homOfLE h).op x) i
  have hW := AdditiveCoproductMatrix.additiveCoproductIsoPi_hom_apply (sectionEvaluation Y W) M x i
  change _ = (p.val.app (op V)) ((freeOn Y I).val.map (homOfLE h).op x) at hV
  change _ = (p.val.app (op W)) x at hW
  exact hV.trans ((PresheafOfModules.naturality_apply p.val (homOfLE h).op x).trans
    (congrArg (Y.presheaf.map (homOfLE h).op) hW.symm))

private theorem framed_restrict_injective {M : X.Modules} {I : Type} [Fintype I]
    (e : M ≅ freeOn X I) (D : X.Opens) (hD : Dense (D : Set X)) (U : X.Opens) :
    Function.Injective (M.val.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op) := by
  let σ := (homOfLE (inf_le_right : D ⊓ U ≤ U)).op
  let u (V : X.Opens) := e.hom.val.app (op V)
  have hu : IsIso (u U) := by
    exact inferInstanceAs (IsIso (((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso e).hom))
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (u U)).injective
  apply (finiteFreeSectionsLinearEquiv X U I).injective
  funext i
  apply sectionRing_restrict_injective D hD U
  rw [← freeCoordinates_restrict inf_le_right, ← freeCoordinates_restrict inf_le_right]
  have h (z : Γ(M,U)) : u (D ⊓ U) (M.val.map σ z) = (freeOn X I).val.map σ (u U z) :=
    PresheafOfModules.naturality_apply e.hom.val σ z
  rw [← h a, ← h b, hab]

/-- A module with finite frames on neighbourhoods of all points has
injective restriction to the intersection of any open with a dense open. -/
theorem module_restrict_injective (M : X.Modules)
    (hM : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      ∃ I : Type, Finite I ∧ Nonempty (M.restrict V.ι ≅ freeOn V.toScheme I))
    (D : X.Opens) (hD : Dense (D : Set X)) (U : X.Opens) :
    Function.Injective (M.val.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op) := by
  intro a b hab
  apply M.isSheaf.section_ext
  intro x hx
  obtain ⟨V, hxV, I, hI, ⟨e⟩⟩ := hM x
  let : Fintype I := Fintype.ofFinite I
  let f := V.ι
  let U' := f ⁻¹ᵁ U
  let D' := f ⁻¹ᵁ D
  let T := f ''ᵁ U'
  have hTU : T ≤ U := by
    change f ''ᵁ (f ⁻¹ᵁ U) ≤ U
    rw [f.image_preimage_eq_opensRange_inf]
    exact inf_le_right
  have hxT : x ∈ T := ⟨⟨x, hxV⟩, hx, rfl⟩
  refine ⟨T, hTU, hxT, ?_⟩
  let E₁ := M.restrictAppIso f U'
  let E₂ := M.restrictAppIso f (D' ⊓ U')
  let r := (homOfLE (inf_le_right : D' ⊓ U' ≤ U')).op
  let i := (homOfLE hTU).op
  have hDU : f ''ᵁ (D' ⊓ U') ≤ D ⊓ U := by
    rintro y ⟨z, hz, rfl⟩
    exact hz
  let j := (homOfLE hDU).op
  have hR (s : Γ(M,U)) :
      E₂.hom ((M.restrict f).val.map r (E₁.inv (M.val.map i s))) =
        M.val.map j (M.val.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op s) := by
    change E₂.hom ((M.restrict f).presheaf.map r (E₁.inv (M.val.map i s))) = _
    rw [Scheme.Modules.map_restrictAppIso_hom_apply]
    have h := ConcreteCategory.congr_hom E₁.inv_hom_id (M.val.map i s)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
    rw [h]
    let t := (homOfLE (Scheme.Hom.image_mono f (inf_le_right : D' ⊓ U' ≤ U'))).op
    let v := (homOfLE (inf_le_right : D ⊓ U ≤ U)).op
    change M.presheaf.map t (M.presheaf.map i s) = M.presheaf.map j (M.presheaf.map v s)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    exact congrArg (fun u => M.presheaf.map u s) (Subsingleton.elim (i ≫ t) (v ≫ j))
  have h := framed_restrict_injective e D'
    (hD.preimage f.isOpenEmbedding.isOpenMap) U'
  apply (ConcreteCategory.bijective_of_isIso E₁.inv).injective
  apply h
  apply (ConcreteCategory.bijective_of_isIso E₂.hom).injective
  exact (hR a).trans ((congrArg (M.val.map j) hab).trans (hR b).symm)

#print axioms sectionRing_restrict_injective
#print axioms module_restrict_injective

end
end MumfordUpstream.IntegralModuleDenseRestriction
