import MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
import MumfordUpstream.NativeGlobalFormPullback
import OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections

/-! If the scheme has no global degree-k algebraic forms, its kth Hodge
filtration in degree k is zero. This uses first-degree representatives
of the actual sheaf truncation. -/

namespace MumfordUpstream.AlgebraicTopFiltrationVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD.HodgeFiltration
open OAI.AlgebraicGeometry.ComplexMultiplication.DerivedShiftedLowestDegree
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.NativeGlobalFormPullback

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev C (X : Over complexBase) := Algebraic.Sheaves.ComplexSheaves X
private abbrev A (X : Over complexBase) := Algebraic.Sheaves.constantComplexSheaf X
private abbrev T (X : Over complexBase) (k : ℕ) := algebraicTruncationComplexInt X (k : ℤ)
private abbrev LInt (X : Over complexBase) (k : ℕ) :=
  (Algebraic.Sheaves.algebraicDeRhamSheafComplexInt X).X (k : ℤ)

theorem truncation_isStrictlyGE (X : Over complexBase) (k : ℕ) :
    (T X k).IsStrictlyGE (k : ℤ) := by
  constructor
  intro i hi
  let e := ComplexShape.embeddingUpIntGE 0
  let L := brutal (Algebraic.Sheaves.algebraicDeRhamSheafComplex X) (k : ℤ)
  change IsZero ((L.extend e).X i)
  have hbelow : i < (k : ℤ) := by
    by_contra! h
    apply hi (i - (k : ℤ)).toNat
    change (k : ℤ) + ((i - (k : ℤ)).toNat : ℤ) = i
    omega
  by_cases h : ∃ j : ℕ, e.f j = i
  · obtain ⟨j,hj⟩ := h
    have hi' : e.f j < (k : ℤ) := hj.symm ▸ hbelow
    have hj' : (j : ℤ) < k := by simpa [e] using hi'
    exact (Brutal.Complex.brutal_isZero_X_below _ (k : ℤ) j hj').of_iso (L.extendXIso e hj)
  · exact L.isZero_extend_X e i (fun j hj => h ⟨j,hj⟩)

def truncationFirstTermIso (X : Over complexBase) (k : ℕ) :
    (T X k).X (k : ℤ) ≅ LInt X k := by
  let e := ComplexShape.embeddingUpIntGE 0
  let D := Algebraic.Sheaves.algebraicDeRhamSheafComplex X
  let L := brutal D (k : ℤ)
  have hk : e.f k = (k : ℤ) := by simp [e, ComplexShape.embeddingUpIntGE]
  let a := L.extendXIso e hk
  let b := BrutalComplexMap.Hodge.brutalRetainedTermIso D (k : ℤ) k le_rfl
  let c := (HomologicalComplex.eval (C X) (.up ℤ) (k : ℤ)).mapIso
    (Analytic.De.algebraicSheafIntExtensionIso X).symm
  exact a ≪≫ b ≪≫ (D.extendXIso e hk).symm ≪≫ c

theorem algebraicTruncatedClass_eq_zero_of_no_globalForms (X : Over complexBase) (k : ℕ)
    (h : ∀ ω : FormSection X (k : ℤ), ω = 0) (a : algebraicTruncatedCohomology X k (k : ℤ)) :
    a = 0 := by
  let K := T X k
  let : K.IsStrictlyGE (k : ℤ) := truncation_isStrictlyGE X k
  let B := (CochainComplex.singleFunctor (C X) 0).obj (A X)
  obtain ⟨g,hg⟩ := shiftedDerivedMap_surjective_from_single (A X) K (k : ℤ) a
  let e := truncationFirstTermIso X k
  let E := ConstantSheafSections.constantHomSectionsLinearEquiv (LInt X k)
  have hu (v : A X ⟶ K.X (k : ℤ)) : v = 0 := by
    apply (cancel_mono e.hom).mp
    apply E.injective
    exact (h _).trans (h _).symm
  have hg0 : g = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i = 0
    · subst i
      let eA := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (A X)
      let eK := K.shiftFunctorObjXIso (k : ℤ) 0 (k : ℤ) (by simp)
      apply (cancel_epi eA.inv).mp
      apply (cancel_mono eK.hom).mp
      simp only [Category.assoc, HomologicalComplex.zero_f, zero_comp, comp_zero]
      exact hu _
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (A X) i hi).eq_of_src _ _
  rw [← hg, hg0]
  simp [ShiftedHom.map]

theorem algebraicTopFiltration_eq_bot_of_no_globalForms (X : Over complexBase) (k : ℕ)
    (h : ∀ ω : FormSection X (k : ℤ), ω = 0) :
    OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter.filtration66
      X k (k : ℤ) = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨b,hb⟩ := (filtration66_mem_iff_truncatedClass X k (k : ℤ) a).mp ha
  rw [algebraicTruncatedClass_eq_zero_of_no_globalForms X k h b, map_zero] at hb
  exact (Submodule.mem_bot ℂ).mpr hb.symm

#print axioms algebraicTopFiltration_eq_bot_of_no_globalForms

end
end MumfordUpstream.AlgebraicTopFiltrationVanishing
