import MumfordUpstream.DerivedFirstFiltrationInjection
import OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD

/-! Injectivity of first-filtration classes when global functions have
zero differential. -/

namespace MumfordUpstream.DerivedFirstFiltrationInjection

open CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD.HodgeFiltration
open OAI.AlgebraicGeometry.ComplexMultiplication.DerivedLowestDegree

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private abbrev e := ComplexShape.embeddingUpIntGE 0
private abbrev J := e.extendFunctor C
private abbrev single₀ := CochainComplex.single₀ C

private def degreeZeroProjection (K : CochainComplex C ℕ) : K ⟶ single₀.obj (K.X 0) :=
  (CochainComplex.toSingle₀Equiv K (K.X 0)).symm (𝟙 _)

private def firstTruncationSequence (K : CochainComplex C ℕ) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (inclusion K 1) (degreeZeroProjection K) (by
    apply HomologicalComplex.Hom.ext
    funext i
    cases i
    · change inclusionTerm K 1 0 ≫ _ = _
      simp [inclusionTerm]
    · simp [degreeZeroProjection])

private theorem firstTruncationSequence_shortExact (K : CochainComplex C ℕ) :
    (firstTruncationSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let S := (firstTruncationSequence K).map (HomologicalComplex.eval C (.up ℕ) i)
  change S.ShortExact
  cases i with
  | zero =>
    have hZ : IsZero S.X₁ := by
      change IsZero (term K 1 0)
      simpa [term] using isZero_zero C
    have h : IsIso S.g := by
      change IsIso ((degreeZeroProjection K).f 0)
      rw [degreeZeroProjection,CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
      infer_instance
    let : IsIso S.g := h
    have hf : S.f = 0 := hZ.eq_of_src S.f 0
    exact ShortComplex.ShortExact.mk' (S := S)
      ((S.exact_iff_mono hf).mpr inferInstance) (hZ.mono S.f) inferInstance
  | succ i =>
    have hZ : IsZero S.X₃ := HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (K.X 0)
      (i+1) (by omega)
    have h : IsIso S.f := by
      change IsIso (inclusionTerm K 1 (i+1))
      have h' : (1 : ℤ) ≤ ((i+1 : ℕ) : ℤ) := by omega
      unfold inclusionTerm
      rw [dite_eq_left h']
      infer_instance
    let : IsIso S.f := h
    have hg : S.g = 0 := hZ.eq_of_tgt S.g 0
    exact ShortComplex.ShortExact.mk' (S := S)
      ((S.exact_iff_epi hg).mpr inferInstance) inferInstance (hZ.epi S.g)

private theorem firstTruncationSequence_extended_shortExact (K : CochainComplex C ℕ) :
    ((firstTruncationSequence K).map J).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  by_cases h : ∃ i : ℕ, e.f i = j
  · obtain ⟨i,hi⟩ := h
    let E := e.extendFunctorCompEvalIso C hi
    let f := (firstTruncationSequence K).mapNatIso E
    exact (ShortComplex.shortExact_iff_of_iso f).mpr
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
        (firstTruncationSequence_shortExact K) i)
  · have hz (L : CochainComplex C ℕ) : IsZero ((L.extend e).X j) :=
      L.isZero_extend_X e j (fun i hi => h ⟨i,hi⟩)
    let S := ((firstTruncationSequence K).map J).map (HomologicalComplex.eval C (.up ℤ) j)
    change S.ShortExact
    exact ShortComplex.ShortExact.mk' (S := S)
      (ShortComplex.exact_of_isZero_X₂ S (hz K)) ((hz (brutal K 1)).mono S.f)
      ((hz (single₀.obj (K.X 0))).epi S.g)

/-- A global closed degree-one form can vanish in unfiltered
hypercohomology only if it comes from a degree-zero section. -/
theorem firstTruncationClass_injective_of_degreeZeroClosed (K : CochainComplex C ℕ) (A : C)
    (hA : ∀ v : A ⟶ K.X 0, v ≫ K.d 0 1 = 0) :
    Function.Injective (fun u : (DerivedCategory.singleFunctor C 0).obj A ⟶
      (DerivedCategory.Q.obj ((brutal K 1).extend e))⟦(1 : ℤ)⟧ =>
      u ≫ (DerivedCategory.Q.map (HomologicalComplex.extendMap (inclusion K 1) e))⟦(1 : ℤ)⟧') := by
  let S := (firstTruncationSequence K).map J
  let A₀ := (CochainComplex.singleFunctor C (0 : ℤ)).obj A
  let O₀ := single₀.obj (K.X 0)
  let E := HomologicalComplex.extendSingleIso e A (0 : ℕ) (0 : ℤ) rfl
  apply injective_shifted_postcompose_of_surjective (S := S)
    (firstTruncationSequence_extended_shortExact K) (DerivedCategory.Q.obj A₀)
  intro q
  let O : CochainComplex C ℤ := O₀.extend e
  let : O.IsStrictlyGE 0 := by
    constructor
    intro i hi
    exact O₀.isZero_extend_X e i hi
  obtain ⟨v,hv⟩ := derivedMap_surjective_from_single A O 0 q
  let W := e.fullyFaithfulExtendFunctor C
  let v₀ : single₀.obj A ⟶ O₀ := W.preimage (E.hom ≫ v)
  let g := (CochainComplex.fromSingle₀Equiv K A).symm ⟨v₀.f 0,hA (v₀.f 0)⟩
  have hg : g ≫ degreeZeroProjection K = v₀ := by
    apply (CochainComplex.toSingle₀Equiv (single₀.obj A) (K.X 0)).injective
    change g.f 0 ≫ (degreeZeroProjection K).f 0 = v₀.f 0
    simp [g,degreeZeroProjection]
  let w : A₀ ⟶ K.extend e := E.inv ≫ J.map g
  have hw : w ≫ J.map (degreeZeroProjection K) = v := by
    dsimp only [w]
    rw [Category.assoc,← Functor.map_comp,hg]
    have hv₀ : J.map v₀ = E.hom ≫ v := W.map_preimage _
    rw [hv₀,Iso.inv_hom_id_assoc]
  refine ⟨DerivedCategory.Q.map w,?_⟩
  change DerivedCategory.Q.map w ≫ DerivedCategory.Q.map (J.map (degreeZeroProjection K)) = q
  rw [← Functor.map_comp, hw]
  exact hv

#print axioms firstTruncationClass_injective_of_degreeZeroClosed

end

end MumfordUpstream.DerivedFirstFiltrationInjection
