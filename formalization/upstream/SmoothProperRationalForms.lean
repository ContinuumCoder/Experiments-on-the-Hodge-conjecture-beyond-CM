import MumfordUpstream.ProperRationalPointForms
import MumfordUpstream.GenericAffineCoefficients
import MumfordUpstream.SmoothAffineFormBasis

/-! Smooth proper complex varieties with a purely transcendental function
field have no positive-degree global algebraic differential forms. -/

namespace MumfordUpstream.SmoothProperRationalForms

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.AffineNativeForms MumfordUpstream.NativeGlobalFormPullback
open MumfordUpstream.ProperRationalPointForms MumfordUpstream.ProperGlobalFormVanishing
open MumfordUpstream.ProjectiveRatioField MumfordUpstream.GenericFormFaithfulness
open MumfordUpstream.GenericAffineCoefficients MumfordUpstream.SmoothAffineFormBasis

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

/-- A smooth proper complex scheme has no positive-degree global forms when
it is integral and its generic stalk is a rational function field. The
specified field point supplies the rational coordinates. -/
theorem positive_globalForm_eq_zero_of_rational_generic
    (ι : Type) [LinearOrder ι] [Fintype ι] {Y : Over complexBase}
    [IsIntegral Y.left] [Smooth Y.hom] [IsProper Y.hom]
    (g : affineOver (RatField ι) ⟶ Y)
    (hgen : g.left (IsLocalRing.closedPoint (RatField ι)) = genericPoint Y.left)
    [IsIso (Scheme.stalkClosedPointTo g.left)]
    (k : ℕ) (hk : 0 < k) (ω : FormSection Y (k : ℤ)) : ω = 0 := by
  have hi : Function.Injective (formSectionPullback g (k : ℤ)) := by
    apply formSectionPullback_injective_of_rawBasis
    intro V x hx
    obtain ⟨U,hUV,hxU,hUa,hUfree⟩ := exists_affineFree_differentials_within Y V x hx
    let hUnonempty : Nonempty U := ⟨⟨x,hxU⟩⟩
    have hηU : genericPoint Y.left ∈ U :=
      ((genericPoint_spec Y.left).mem_open_set_iff U.isOpen).mpr
        (by simpa using hUnonempty)
    have hpre : g.left ⁻¹ᵁ U = ⊤ :=
      Scheme.preimage_eq_top_of_closedPoint_mem g.left (hgen.symm ▸ hηU)
    exact ⟨U,hUV,hxU,hpre,
      rawFormPullback_injective_at_genericAffine g hgen U hUa k⟩
  have hLocal : Function.Injective (pullbackToLocalExterior g k) :=
    ((ConcreteCategory.isIso_iff_bijective (specLocalExteriorIso (RatField ι) k).hom).mp
      inferInstance).injective.comp hi
  exact hLocal ((positive_form_pullback_at_rational_function_field_eq_zero ι g k hk ω).trans
    (map_zero _).symm)

#print axioms positive_globalForm_eq_zero_of_rational_generic

end
end MumfordUpstream.SmoothProperRationalForms
