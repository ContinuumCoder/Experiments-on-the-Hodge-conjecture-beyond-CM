import Mumford.CubicToricAmpleIdeal
import OAI.AlgebraicGeometry.Resolution.Blowups.ChartLift

/-! The monomial chart rings receive the native affine Rees chart
maps. The center ideal becomes the displayed regular principal
ideal, and the universal map agrees with the ambient coordinates. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 9600000
set_option backward.isDefEq.respectTransparency false

abbrev AmpleChartRing (a : Fin 29) := NewtonFaceRing (maximalFace a)

abbrev AmpleBlowupChart (a : Fin 29) := Blowup.Charts.Construction.blowupChart ampleMonomialIdeal (ampleVertexGenerator a)

def ampleChartBaseMap (a : Fin 29) : NewtonAmbientRing →+* AmpleChartRing a :=
  ambientRingToFace (maximalFace a)

def ampleRatioExponent (a : Fin 29) (g : AmpleGeneratorIndex) : rayCharacterMonoid (maximalFace a) :=
  ⟨ampleGeneratorCharacter g - ampleVertexCharacter a,fun p hp => by
    obtain ⟨i,hi⟩ := (mem_chartRaySet a p).mp hp
    rw [hi,← chartCharacterPowers_eq_pairing]
    cases g with
    | inl b => exact ampleVertex_ratio_regular a b i
    | inr b => exact ampleEdge_ratio_regular a b.1 i b.2⟩

def ampleRatioElement (a : Fin 29) (g : AmpleGeneratorIndex) : AmpleChartRing a :=
  AddMonoidAlgebra.single (ampleRatioExponent a g) 1

theorem ampleRatioElement_spec (a : Fin 29) (g : AmpleGeneratorIndex) :
    ampleChartBaseMap a (ampleVertexGenerator a).val * ampleRatioElement a g =
      ampleChartBaseMap a (ampleGeneratorMonomial g) := by
  apply (rayRingToLaurent_injective (maximalFace a))
  rw [map_mul]
  have hBase (p : NewtonAmbientRing) :
      rayRingToLaurent (maximalFace a) (ampleChartBaseMap a p) = ambientToLaurent p :=
    DFunLike.congr_fun (ambientToLaurent_factor (maximalFace a)) p
  rw [hBase,hBase]
  change _ * _ = _
  have hRatio : rayRingToLaurent (maximalFace a) (ampleRatioElement a g) =
      AddMonoidAlgebra.single (ampleGeneratorCharacter g - ampleVertexCharacter a) 1 := by
    simp [rayRingToLaurent,ampleRatioElement,canonicalCharacterInclusion,ampleRatioExponent]
  change ambientToLaurent (ampleGeneratorMonomial (Sum.inl a)) * _ = _
  rw [ambientToLaurent_ampleGenerator,ambientToLaurent_ampleGenerator,hRatio,
    AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  change ampleVertexCharacter a + (ampleGeneratorCharacter g - ampleVertexCharacter a) = ampleGeneratorCharacter g
  abel

theorem ampleChart_principal (a : Fin 29) :
    ampleMonomialIdeal.map (ampleChartBaseMap a) = Ideal.span {(ampleChartBaseMap a) (ampleVertexGenerator a).val} := by
  apply le_antisymm
  · change (Ideal.span (Set.range ampleGeneratorMonomial)).map (ampleChartBaseMap a) ≤ _
    rw [Ideal.map_span,Ideal.span_le]
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨ampleRatioElement a g,(ampleRatioElement_spec a g).symm⟩
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (ampleVertexGenerator a).property

theorem ampleChart_regular (a : Fin 29) : IsRegular ((ampleChartBaseMap a) (ampleVertexGenerator a).val) := by
  let F := rayRingToLaurent (maximalFace a)
  have hUnit : IsUnit (F (ampleChartBaseMap a (ampleVertexGenerator a).val)) :=
    DFunLike.congr_fun (ambientToLaurent_factor (maximalFace a)) (ampleVertexGenerator a).val ▸
      ampleVertexToLaurent_isUnit a
  have hf := rayRingToLaurent_injective (maximalFace a)
  exact ⟨fun x y h => hf (hUnit.isRegular.left (by simpa only [map_mul] using congrArg F h)),
    fun x y h => hf (hUnit.isRegular.right (by simpa only [map_mul] using congrArg F h))⟩

def ampleBlowupChartLift (a : Fin 29) : AmpleBlowupChart a →+* AmpleChartRing a :=
  ChartLift.Construction.blowupChartLift ampleMonomialIdeal (ampleVertexGenerator a)
    (ampleChartBaseMap a) (ampleChart_principal a) (ampleChart_regular a)

theorem ampleBlowupChartLift_constants (a : Fin 29) (p : NewtonAmbientRing) :
    ampleBlowupChartLift a (Blowup.Charts.Construction.blowupChartConstants ampleMonomialIdeal (ampleVertexGenerator a) p) =
      ampleChartBaseMap a p :=
  ChartLift.Construction.blowupChartLift_constants _ _ _ _ _ _

theorem ampleBlowupChartLift_ratios (a : Fin 29) (g : AmpleGeneratorIndex) :
    ampleBlowupChartLift a
      (ExceptionalIdeal.Construction.blowupChartRatio ampleMonomialIdeal (ampleVertexGenerator a)
        ⟨ampleGeneratorMonomial g,ampleGeneratorMonomial_mem g⟩) = ampleRatioElement a g := by
  apply (ampleChart_regular a).left
  let b : ampleMonomialIdeal := ⟨ampleGeneratorMonomial g,ampleGeneratorMonomial_mem g⟩
  let c := Blowup.Charts.Construction.blowupChartConstants ampleMonomialIdeal (ampleVertexGenerator a)
  let r := ExceptionalIdeal.Construction.blowupChartRatio ampleMonomialIdeal (ampleVertexGenerator a) b
  change ampleChartBaseMap a (ampleVertexGenerator a).val * ampleBlowupChartLift a r =
    ampleChartBaseMap a (ampleVertexGenerator a).val * ampleRatioElement a g
  calc
    _ = ampleBlowupChartLift a (c (ampleVertexGenerator a).val * r) := by
      rw [map_mul]
      exact congrArg (fun z => z * ampleBlowupChartLift a r)
        (ampleBlowupChartLift_constants a (ampleVertexGenerator a).val).symm
    _ = ampleChartBaseMap a (ampleGeneratorMonomial g) := by
      rw [show c (ampleVertexGenerator a).val * r = c b.val from
        ExceptionalIdeal.Construction.blowupChartConstants_mul_ratio ampleMonomialIdeal (ampleVertexGenerator a) b]
      exact ampleBlowupChartLift_constants a b.val
    _ = _ := (ampleRatioElement_spec a g).symm

def ampleLocalizationLaurent (a : Fin 29) : Localization.Away (ampleVertexGenerator a).val →+* LaurentRing :=
  IsLocalization.Away.lift (ampleVertexGenerator a).val (ampleVertexToLaurent_isUnit a)

theorem ampleLocalizationLaurent_injective (a : Fin 29) : Function.Injective (ampleLocalizationLaurent a) := by
  have hNZ : (ampleVertexGenerator a).val ≠ 0 := by
    intro h
    have hU := ampleVertexToLaurent_isUnit a
    rw [h,map_zero] at hU
    exact not_isUnit_zero hU
  have hf : Function.Injective (algebraMap NewtonAmbientRing (Localization.Away (ampleVertexGenerator a).val)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hNZ)
  unfold ampleLocalizationLaurent IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  exact hf.eq_iff.trans ambientToLaurent_injective.eq_iff.symm

theorem ampleBlowupChartLift_injective (a : Fin 29) : Function.Injective (ampleBlowupChartLift a) := by
  let F := rayRingToLaurent (maximalFace a)
  let G := ampleLocalizationLaurent a
  let H := Blowup.Charts.Construction.blowupChartToLocalization ampleMonomialIdeal (ampleVertexGenerator a)
  have he : F.comp (ampleBlowupChartLift a) = G.comp H := by
    apply ChartLift.Construction.blowupChart_hom_ext ampleMonomialIdeal (ampleVertexGenerator a)
      ambientToLaurent (ampleVertexToLaurent_isUnit a).isRegular
    · intro r
      change F (ampleBlowupChartLift a _) = ambientToLaurent r
      rw [ampleBlowupChartLift_constants]
      exact DFunLike.congr_fun (ambientToLaurent_factor (maximalFace a)) r
    · intro r
      change G (H _) = ambientToLaurent r
      rw [show H = Blowup.Charts.Construction.blowupChartToLocalization ampleMonomialIdeal (ampleVertexGenerator a) from rfl,
        Blowup.Charts.Construction.blowupChartToLocalization_constants]
      exact IsLocalization.Away.lift_eq _ _ _
  intro x y hxy
  apply Blowup.Charts.Construction.blowupChartToLocalization_injective ampleMonomialIdeal (ampleVertexGenerator a)
  apply ampleLocalizationLaurent_injective a
  change (G.comp H) x = (G.comp H) y
  rw [← he]
  exact congrArg F hxy

#print axioms ampleChart_principal
#print axioms ampleBlowupChartLift_ratios
#print axioms ampleBlowupChartLift_injective

end
end Mumford.Cubic.Toric
