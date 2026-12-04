import OAI.AlgebraicGeometry.ComplexMultiplication.DerivedShiftedLowestDegree
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-! Two low-degree facts for the inclusion of the first de Rham filtration. -/

namespace MumfordUpstream.DerivedFirstFiltrationInjection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

set_option backward.isDefEq.respectTransparency false in
/-- A complex with no lower terms detects maps from a single object by
the homology in its first degree. -/
theorem derivedMap_injective_from_single (A : C) (K : CochainComplex C ℤ)
    (n : ℤ) [K.IsStrictlyGE n] :
    Function.Injective (fun f : (CochainComplex.singleFunctor C n).obj A ⟶ K =>
      DerivedCategory.Q.map f) := by
  let L := (CochainComplex.singleFunctor C n).obj A
  intro f g hfg
  let e := DerivedCategory.homologyFunctorFactors C n
  have hMap : (HomologicalComplex.homologyFunctor C (.up ℤ) n).map f =
      (HomologicalComplex.homologyFunctor C (.up ℤ) n).map g := by
    apply (cancel_epi (e.hom.app L)).mp
    rw [← e.hom.naturality f,← e.hom.naturality g]
    exact congrArg (fun a => (DerivedCategory.homologyFunctor C n).map a ≫ e.hom.app K) hfg
  let : IsIso (K.homologyπ n) := K.isIso_homologyπ (n-1) n (by simp)
    ((CochainComplex.isZero_of_isStrictlyGE K n (n-1) (by omega)).eq_of_src _ _)
  have hc : HomologicalComplex.cyclesMap f n = HomologicalComplex.cyclesMap g n := by
    apply (cancel_mono (K.homologyπ n)).mp
    rw [← HomologicalComplex.homologyπ_naturality,← HomologicalComplex.homologyπ_naturality]
    exact congrArg (L.homologyπ n ≫ ·) hMap
  let : IsIso (L.iCycles n) := L.isIso_iCycles n (n+1) (by simp)
    ((HomologicalComplex.isZero_single_obj_X (.up ℤ) n A (n+1) (by omega)).eq_of_tgt _ _)
  have hfn : f.f n = g.f n := by
    apply (cancel_epi (L.iCycles n)).mp
    rw [← HomologicalComplex.cyclesMap_i,← HomologicalComplex.cyclesMap_i,hc]
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = n
  · subst i
    exact hfn
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n A i hi).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- In a short exact sequence of complexes, surjectivity on degree-zero
derived maps implies injectivity on the degree-one maps of the first arrow. -/
theorem injective_shifted_postcompose_of_surjective {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (A : DerivedCategory C)
    (h : Function.Surjective (fun f : A ⟶ DerivedCategory.Q.obj S.X₂ =>
      f ≫ DerivedCategory.Q.map S.g)) :
    Function.Injective (fun f : A ⟶ (DerivedCategory.Q.obj S.X₁)⟦(1 : ℤ)⟧ =>
      f ≫ (DerivedCategory.Q.map S.f)⟦(1 : ℤ)⟧') := by
  let T := DerivedCategory.triangleOfSES hS
  have hT := DerivedCategory.triangleOfSES_distinguished hS
  let F := preadditiveCoyoneda.obj (op A)
  let e := shiftFunctorZero (DerivedCategory C) ℤ
  have h₂ : Epi ((F.shift (0 : ℤ)).map T.mor₂) := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro f
    change A ⟶ T.obj₃⟦(0 : ℤ)⟧ at f
    obtain ⟨k,hk⟩ := h (f ≫ e.hom.app T.obj₃)
    refine ⟨k ≫ e.inv.app T.obj₂,?_⟩
    change (k ≫ e.inv.app T.obj₂) ≫ T.mor₂⟦(0 : ℤ)⟧' = f
    have he : e.inv.app T.obj₂ ≫ T.mor₂⟦(0 : ℤ)⟧' = T.mor₂ ≫ e.inv.app T.obj₃ :=
      (e.inv.naturality T.mor₂).symm
    rw [Category.assoc,he,← Category.assoc]
    change (k ≫ DerivedCategory.Q.map S.g) ≫ e.inv.app T.obj₃ = f
    have hk' : k ≫ DerivedCategory.Q.map S.g = f ≫ e.hom.app T.obj₃ := hk
    refine (congrArg (fun g : A ⟶ T.obj₃ => g ≫ e.inv.app T.obj₃) hk').trans ?_
    have hId : e.hom.app T.obj₃ ≫ e.inv.app T.obj₃ = 𝟙 _ := (e.app T.obj₃).hom_inv_id
    rw [Category.assoc,hId,Category.comp_id]
  have hδ := (F.homologySequence_epi_shift_map_mor₂_iff T hT 0 1 (by norm_num)).mp h₂
  have h₁ := (F.homologySequence_mono_shift_map_mor₁_iff T hT 0 1 (by norm_num)).mpr hδ
  exact (AddCommGrpCat.mono_iff_injective _).mp h₁

#print axioms derivedMap_injective_from_single
#print axioms injective_shifted_postcompose_of_surjective

end

end MumfordUpstream.DerivedFirstFiltrationInjection
