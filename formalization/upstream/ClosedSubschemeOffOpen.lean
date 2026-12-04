import MumfordUpstream.CubicAlgebraicDivisorOverlap
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Identifying the closed divisor and the exceptional complement on a
common scheme identifies the unclosed restrictions used in strict
transform constructions. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicDivisorOverlap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def offOpenInclusion {X Y : Scheme.{0}} (i : X ⟶ Y) (U : Y.Opens) :
    (i ⁻¹ᵁ U).toScheme ⟶ Y := (i ⁻¹ᵁ U).ι ≫ i

theorem offOpenInclusion_pullback {X' X Y' Y : Scheme.{0}}
    {u : X' ⟶ X} {v : X' ⟶ Y'} {i : X ⟶ Y} {f : Y' ⟶ Y}
    (H : IsPullback u v i f) (U : Y.Opens) :
    ∃ a : (v ⁻¹ᵁ (f ⁻¹ᵁ U)).toScheme ⟶ (i ⁻¹ᵁ U).toScheme,
      IsPullback a (offOpenInclusion v (f ⁻¹ᵁ U)) (offOpenInclusion i U) f := by
  have h : u ⁻¹ᵁ (i ⁻¹ᵁ U) = v ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
  let E := X'.isoOfEq h
  let a := E.inv ≫ (u ∣_ i ⁻¹ᵁ U)
  have H' : IsPullback a (v ⁻¹ᵁ (f ⁻¹ᵁ U)).ι (i ⁻¹ᵁ U).ι u := by
    refine (isPullback_morphismRestrict u (i ⁻¹ᵁ U)).of_iso E (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (u ∣_ i ⁻¹ᵁ U) ≫ 𝟙 _ = E.hom ≫ E.inv ≫ (u ∣_ i ⁻¹ᵁ U)
      rw [Category.comp_id, Iso.hom_inv_id_assoc]
    · change (u ⁻¹ᵁ (i ⁻¹ᵁ U)).ι ≫ 𝟙 _ = E.hom ≫ (v ⁻¹ᵁ (f ⁻¹ᵁ U)).ι
      rw [Category.comp_id, Scheme.isoOfEq_hom_ι X' h]
    · simp
    · simp
  exact ⟨a, H'.paste_vert H⟩

/-- The kernel of the restriction to the complement depends on the
underlying closed subscheme and the chosen open in the target. -/
theorem offOpenInclusion_ker_eq {X X' Y : Scheme.{0}} (i : X ⟶ Y) (j : X' ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (h : i.ker = j.ker) (U : Y.Opens) :
    (offOpenInclusion i U).ker = (offOpenInclusion j U).ker := by
  let E := closedImmersionsIso_of_sameKernel i j h
  have hE : E.hom ≫ j = i := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  have hU : E.hom ⁻¹ᵁ (j ⁻¹ᵁ U) = i ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hE]
  let a := (X.isoOfEq hU).inv ≫ (E.hom ∣_ (j ⁻¹ᵁ U))
  let : IsIso a := inferInstanceAs (IsIso ((X.isoOfEq hU).inv ≫ (E.hom ∣_ (j ⁻¹ᵁ U))))
  have ha : a ≫ offOpenInclusion j U = offOpenInclusion i U := by
    change ((X.isoOfEq hU).inv ≫ (E.hom ∣_ (j ⁻¹ᵁ U))) ≫ (j ⁻¹ᵁ U).ι ≫ j =
      (i ⁻¹ᵁ U).ι ≫ i
    rw [Category.assoc, morphismRestrict_ι_assoc, Scheme.isoOfEq_inv_ι_assoc X hU, hE]
  rw [← ha, Scheme.Hom.ker_comp_of_isIso]

#print axioms offOpenInclusion_pullback
#print axioms offOpenInclusion_ker_eq

end

end MumfordUpstream
