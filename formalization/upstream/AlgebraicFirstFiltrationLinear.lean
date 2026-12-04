import MumfordUpstream.AlgebraicFirstFiltrationCochain
import MumfordUpstream.AlgebraicZeroFormSections

/-! Complex-linear maps out of the actual closed representatives of the first filtration. -/

namespace MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme
open Opposite MumfordUpstream.DerivedFirstFiltrationInjection

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev C (X : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.ComplexSheaves X
private abbrev A (X : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.constantComplexSheaf X
private abbrev T (X : Over ProjectiveSpace.complexBase) := algebraicTruncationComplexInt X 1
private abbrev S (X : Over ProjectiveSpace.complexBase) := CochainComplex.singleFunctor (C X) 0

variable (X : Over ProjectiveSpace.complexBase)

def firstTruncationClosedRepresentatives : Submodule ℂ (A X ⟶ (T X).X 1) :=
  (Linear.rightComp ℂ (A X) ((T X).d 1 2)).ker

theorem firstTruncationClosedRepresentatives_closed (u : firstTruncationClosedRepresentatives X) :
    u.val ≫ (T X).d 1 2 = 0 := u.property

private def closedRepresentativeShifted : firstTruncationClosedRepresentatives X →ₗ[ℂ]
    ShiftedHom ((S X).obj (A X)) (T X) (1 : ℤ) where
  toFun u := firstTruncationClosedMap X u.val (firstTruncationClosedRepresentatives_closed X u)
  map_add' u v := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i = 0
    · subst i
      change (firstTruncationClosedMap X (u.val + v.val) _).f 0 =
        (firstTruncationClosedMap X u.val _).f 0 + (firstTruncationClosedMap X v.val _).f 0
      simp only [firstTruncationClosedMap_f_zero, Preadditive.add_comp, Preadditive.comp_add]
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (A X) i hi).eq_of_src _ _
  map_smul' r u := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i = 0
    · subst i
      change (firstTruncationClosedMap X (r • u.val) _).f 0 =
        r • (firstTruncationClosedMap X u.val _).f 0
      simp only [firstTruncationClosedMap_f_zero, Linear.comp_smul, Linear.smul_comp]
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (A X) i hi).eq_of_src _ _

private def closedRepresentativeTruncatedClass : firstTruncationClosedRepresentatives X →ₗ[ℂ]
    algebraicTruncatedCohomology X 1 1 where
  toFun u := (closedRepresentativeShifted X u).map DerivedCategory.Q
  map_add' u v := by
    simp only [map_add, ShiftedHom.map, Functor.map_add, Preadditive.add_comp]
  map_smul' r u := by
    simp only [map_smul, ShiftedHom.map, Functor.map_smul, Linear.smul_comp, RingHom.id_apply]

/-- The original inclusion of the filtered class is linear in the closed
representative, with precisely the original filtration as its range. -/
def firstTruncationClosedClass : firstTruncationClosedRepresentatives X →ₗ[ℂ]
    Algebraic.Sheaves.algebraicDeRham X 1 :=
  (algebraicTruncationClass X 1 1).comp (closedRepresentativeTruncatedClass X)

theorem firstTruncationClosedClass_apply (u : firstTruncationClosedRepresentatives X) :
    firstTruncationClosedClass X u = algebraicTruncationClass X 1 1
      ((firstTruncationClosedMap X u.val (firstTruncationClosedRepresentatives_closed X u)).map DerivedCategory.Q) := rfl

theorem firstTruncationClosedClass_range : (firstTruncationClosedClass X).range =
    OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter.filtration66 X 1 1 := by
  ext a
  constructor
  · rintro ⟨u, rfl⟩
    apply (filtration66_mem_iff_truncatedClass X 1 1 _).mpr
    exact ⟨_, rfl⟩
  · intro ha
    obtain ⟨u,hu,h⟩ := algebraicFilteredH1_has_closedRepresentative X a ha
    exact ⟨⟨u,hu⟩, h⟩

/-- The closed global representatives are faithful in unfiltered degree
one when the scheme has only constant global regular functions. -/
theorem firstTruncationClosedClass_injective
    (h : Function.Surjective (algebraMap ℂ ((Algebraic.Sheaves.sectionAlgebraFunctor X).obj (op ⊤)))) :
    Function.Injective (firstTruncationClosedClass X) := by
  let : (T X).IsStrictlyGE 1 := firstTruncation_isStrictlyGE X
  let : ((T X)⟦(1 : ℤ)⟧).IsStrictlyGE 0 := (T X).isStrictlyGE_shift 1 1 0 (by decide)
  intro u v huv
  rw [firstTruncationClosedClass_apply,firstTruncationClosedClass_apply] at huv
  let g₁ := firstTruncationClosedMap X u.val (firstTruncationClosedRepresentatives_closed X u)
  let g₂ := firstTruncationClosedMap X v.val (firstTruncationClosedRepresentatives_closed X v)
  let q := DerivedCategory.Q (C := C X)
  let e := (q.commShiftIso (1 : ℤ)).app (T X)
  have h' : g₁.map q = g₂.map q :=
    algebraicTruncationClass_one_injective_of_constants X h huv
  change q.map g₁ ≫ e.hom = q.map g₂ ≫ e.hom at h'
  have hm : q.map g₁ = q.map g₂ := (cancel_mono e.hom).mp h'
  have hf : g₁ = g₂ :=
    derivedMap_injective_from_single (A X) ((T X)⟦(1 : ℤ)⟧) 0 hm
  apply Subtype.ext
  have hc := congrArg (fun f : ShiftedHom ((S X).obj (A X)) (T X) (1 : ℤ) => f.f 0) hf
  change (firstTruncationClosedMap X u.val _).f 0 = (firstTruncationClosedMap X v.val _).f 0 at hc
  rw [firstTruncationClosedMap_f_zero,firstTruncationClosedMap_f_zero] at hc
  exact (cancel_mono ((T X).shiftFunctorObjXIso 1 0 1 rfl).inv).mp
    ((cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (A X)).hom).mp
      (by simpa only [Category.assoc] using hc))

variable {X} {Y : Over ProjectiveSpace.complexBase} (f : X ⟶ Y)

/-- The representative pullback restricts to the original closed subspace. -/
def firstTruncationClosedPullback : firstTruncationClosedRepresentatives Y →ₗ[ℂ]
    firstTruncationClosedRepresentatives X where
  toFun u := ⟨firstTruncationRepresentativePullback f u.val,
    firstTruncationRepresentativePullback_closed f u.val (firstTruncationClosedRepresentatives_closed Y u)⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [firstTruncationRepresentativePullback, Submodule.coe_add, Functor.map_add,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r u := by
    apply Subtype.ext
    simp only [firstTruncationRepresentativePullback, Submodule.coe_smul, Functor.map_smul,
      Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

#print axioms firstTruncationClosedClass_range
#print axioms firstTruncationClosedClass_injective
#print axioms firstTruncationClosedPullback

end

end MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
