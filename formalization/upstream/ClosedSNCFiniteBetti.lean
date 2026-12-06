import MumfordUpstream.CompactSNCTupleNerve

/-! The restriction to the finite zeroth SNC term is detected by the
restrictions to the original projective divisors. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits Opposite Set
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1200
set_option maxHeartbeats 2750000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

private theorem bettiMap_comp {R : Type} [Ring R] (M : ModuleCat R) (n : ℕ)
    {X Y Z : CS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    schemeBettiMap M n (f ≫ g) = schemeBettiMap M n g ≫ schemeBettiMap M n f :=
  (schemeBettiFunctor M n).map_comp g.op f.op

namespace FiniteSmoothProjectiveCoproduct

private theorem exists_component_factor {I : Type} [Fintype I]
    (P : I → SmoothProjectivePresentation) (c : irreducibleComponents (presentation P).carrier) :
    ∃ (i : I) (v : ((presentation P).componentVariety c).toOver ⟶ (P i).toOver),
      v ≫ inclusion P i = (presentation P).componentInclusionOver c := by
  let T := presentation P
  let V := T.componentVariety c
  let e := T.componentInclusionOver c
  let A := fun i => (P i).carrier
  let : IsIntegral V.toOver.left := V.property
  obtain ⟨⟨i⟩, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (Discrete.functor A) (e.left (genericPoint V.toOver.left))
  let s := inclusion P i
  let : IsOpenImmersion s.left := inferInstanceAs (IsOpenImmersion (Sigma.ι A i))
  let : IsProper s.left :=
    @IsProper.of_comp _ _ _ s.left T.structureMap
      (s.w.symm ▸ (P i).isProper) T.isProper.toIsSeparated
  have hClosed : IsClosed (range s.left) := by
    rw [← image_univ]
    exact s.left.isClosedMap _ isClosed_univ
  have hRange : range e.left ⊆ range s.left := by
    rintro _ ⟨y,rfl⟩
    exact ((genericPoint_specializes y).map e.left.continuous).mem_closed hClosed ⟨x,hx⟩
  let g := IsOpenImmersion.lift s.left e.left hRange
  have hg : g ≫ s.left = e.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨i, Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  change g ≫ (P i).toOver.hom = V.toOver.hom
  rw [← s.w, ← Category.assoc, hg]
  exact e.w

/-- The projective Betti class on a finite coproduct vanishes if its
restrictions to the summands vanish. -/
theorem bettiClass_eq_zero_of_restrict_eq_zero {I R : Type} [Fintype I] [Ring R]
    (P : I → SmoothProjectivePresentation) (M : ModuleCat R) (n : ℕ)
    (a : schemeBetti M (presentation P).toOver n)
    (ha : ∀ i, schemeBettiMap M n (inclusion P i) a = 0) : a = 0 := by
  apply (presentation P).componentBetti_ext M n
  intro c
  obtain ⟨i,v,hv⟩ := exists_component_factor P c
  rw [← hv, bettiMap_comp]
  simp only [ConcreteCategory.comp_apply, ha, map_zero]

#print axioms bettiClass_eq_zero_of_restrict_eq_zero

end FiniteSmoothProjectiveCoproduct

namespace GaussianWeierstrassGraphComparison

open Mumford.Betti
open MumfordUpstream.ProjectiveClosedRotationCodifferential

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

abbrev CompactSNCBoundary.augmentedTupleNerve : SimplicialObject.Augmented SmoothProjectiveSchemeCat :=
  ⟨D.tupleNerve, W.presentation, D.tupleAugmentation⟩

abbrev CompactSNCBoundary.zerothAugmentation : (D.tupleCoproduct (.mk 0)).toOver ⟶ W.toOver :=
  augmentedProjectiveMap D.augmentedTupleNerve

@[reassoc, simp]
theorem CompactSNCBoundary.tupleIncl_zerothAugmentation (t : D.Tuple (.mk 0)) :
    D.tupleIncl t ≫ D.zerothAugmentation = D.tupleAmbient t :=
  FiniteSmoothProjectiveCoproduct.inclusion_desc _ _ _

private theorem tupleAmbient_factor (t : D.Tuple (.mk 0)) :
    ∃ e : (D.tupleStratum t).toOver ⟶ (D.component (t 0)).toOver,
      e ≫ D.inclusion (t 0) = D.tupleAmbient t := by
  let i := D.inclusion (t 0)
  let v := D.tupleAmbient t
  let : IsClosedImmersion i.left := D.closedInclusion (t 0)
  have hKer : i.left.ker ≤ v.left.ker := by
    change i.left.ker ≤ ((D.intersectionIdeal (D.tupleSupport t)).subschemeι).ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    unfold CompactSNCBoundary.intersectionIdeal divisorIntersectionIdeal
    exact le_iSup (fun a : {b // b ∈ D.tupleSupport t} => (D.inclusion a.1).left.ker)
      ⟨t 0, Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let e := IsClosedImmersion.lift i.left v.left hKer
  have he : e ≫ i.left = v.left := IsClosedImmersion.lift_fac _ _ _
  refine ⟨Over.homMk e ?_, Over.OverMorphism.ext he⟩
  rw [← i.w, ← Category.assoc, he]
  exact v.w

/-- Restriction to all original boundary divisors kills the class on the
actual finite zeroth term of the ordered Čech nerve. -/
theorem CompactSNCBoundary.zerothAugmentation_betti_eq_zero {R : Type} [Ring R]
    (M : ModuleCat R) (n : ℕ) (a : schemeBetti M W.toOver n)
    (ha : ∀ i, schemeBettiMap M n (D.inclusion i) a = 0) :
    schemeBettiMap M n D.zerothAugmentation a = 0 := by
  apply FiniteSmoothProjectiveCoproduct.bettiClass_eq_zero_of_restrict_eq_zero
    (fun t : D.Tuple (.mk 0) => D.tupleStratum t) M n
  intro t
  change schemeBettiMap M n (D.tupleIncl t) (schemeBettiMap M n D.zerothAugmentation a) = 0
  rw [← ConcreteCategory.comp_apply, ← bettiMap_comp, D.tupleIncl_zerothAugmentation]
  obtain ⟨e,he⟩ := tupleAmbient_factor D t
  rw [← he, bettiMap_comp, ConcreteCategory.comp_apply, ha, map_zero]

theorem CompactSNCBoundary.zerothAugmentation_rationalClass_eq_zero (n : ℕ)
    (a : W.rationalCohomology n) (ha : ∀ i, pullback (D.inclusion i) n a = 0) :
    schemeBettiMap (ModuleCat.of ℂ ℂ) n D.zerothAugmentation
      (W.rationalCohomologyInclusion n a) = 0 := by
  apply D.zerothAugmentation_betti_eq_zero
  intro i
  have h := ConcreteCategory.congr_hom (schemeBettiRationalInclusion_naturality (D.inclusion i) n) a
  change (D.component i).rationalCohomologyInclusion n (pullback (D.inclusion i) n a) =
    schemeBettiMap (ModuleCat.of ℂ ℂ) n (D.inclusion i) (W.rationalCohomologyInclusion n a) at h
  rw [ha, map_zero] at h
  exact h.symm

#print axioms CompactSNCBoundary.zerothAugmentation_rationalClass_eq_zero

end GaussianWeierstrassGraphComparison

end
end MumfordUpstream
