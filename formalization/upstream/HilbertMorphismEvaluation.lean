import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Loci

/-! The universal morphism on a fixed Hilbert polynomial locus,
its evaluations at marked points, and the locus of a fixed endpoint. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev base {S : Scheme.{0}} := Over.mk (𝟙 S)

private def baseMap {S : Scheme.{0}} (T : Over S) : T ⟶ base :=
  Over.homMk T.hom (Category.comp_id _)

private theorem comp_baseMap {S : Scheme.{0}} {T U : Over S} (a : T ⟶ U) :
    a ≫ baseMap U = baseMap T :=
  Over.OverMorphism.ext a.w

variable {S : Scheme.{0}} {L X : Over S}
  [Flat L.hom] [IsProper L.hom] [LocallyOfFinitePresentation L.hom] [IsSeparated X.hom]
  {B : Has.Core.ProjectivePresentation (L ⨯ X)} {n : ℕ} {P : Fin n → Polynomial ℚ}
  (H : Loci.Core.HilbertHomLoci L X B n P)

/-- The family obtained from the identity of the representing Hom scheme. -/
def universalMorphism (i : Fin n) : H.homScheme ⨯ L ⟶ X :=
  (H.morphismEquivalence.hom.app (Opposite.op H.homScheme) (𝟙 H.homScheme)).val i

theorem universalMorphism_pullback {T : Over S} (a : T ⟶ H.homScheme) (i : Fin n) :
    Limits.prod.map a (𝟙 L) ≫ universalMorphism H i =
      (H.morphismEquivalence.hom.app (Opposite.op T) a).val i := by
  have h := ConcreteCategory.congr_hom (H.morphismEquivalence.hom.naturality a.op) (𝟙 H.homScheme)
  have h' := congrArg (fun w : H.morphismLocus.obj (Opposite.op T) => w.val i) h
  change (H.morphismEquivalence.hom.app (Opposite.op T) (a ≫ 𝟙 H.homScheme)).val i =
    Limits.prod.map a (𝟙 L) ≫ universalMorphism H i at h'
  rw [Category.comp_id] at h'
  exact h'.symm

/-- Every morphism with the indicated graph Hilbert polynomial is the
pullback of the universal morphism by an actual parameter. -/
theorem exists_morphism_parameter {T : Over S}
    (F : (Has.Core.morphismTuples L X n).obj (Opposite.op T))
    (hF : Has.Core.HasGraphPolynomials L X n B P F) :
    ∃ a : T ⟶ H.homScheme, ∀ i, Limits.prod.map a (𝟙 L) ≫ universalMorphism H i = F i := by
  let w : H.morphismLocus.obj (Opposite.op T) := ⟨F, (H.morphism_mem T F).mpr hF⟩
  let a : T ⟶ H.homScheme := (H.morphismEquivalence.app (Opposite.op T)).toEquiv.symm w
  have ha : H.morphismEquivalence.hom.app (Opposite.op T) a = w :=
    (H.morphismEquivalence.app (Opposite.op T)).toEquiv.apply_symm_apply w
  exact ⟨a, fun i => (universalMorphism_pullback H a i).trans (congrArg (fun v => v.val i) ha)⟩

/-- Evaluation at a fixed relative point of the source. -/
def evaluateUniversalMorphism (u : base ⟶ L) (i : Fin n) : H.homScheme ⟶ X :=
  Limits.prod.lift (𝟙 H.homScheme) (baseMap H.homScheme ≫ u) ≫ universalMorphism H i

theorem evaluateUniversalMorphism_at_family {T : Over S} (a : T ⟶ H.homScheme)
    (u : base ⟶ L) (i : Fin n) :
    a ≫ evaluateUniversalMorphism H u i =
      Limits.prod.lift (𝟙 T) (baseMap T ≫ u) ≫
        Limits.prod.map a (𝟙 L) ≫ universalMorphism H i := by
  unfold evaluateUniversalMorphism
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.map_fst,
      Limits.prod.lift_fst_assoc, Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, Limits.prod.lift_snd, Limits.prod.map_snd,
      Limits.prod.lift_snd_assoc, Category.comp_id]
    rw [← Category.assoc, comp_baseMap]

theorem evaluateUniversalMorphism_at_parameter (a : base ⟶ H.homScheme) (u : base ⟶ L) (i : Fin n) :
    a ≫ evaluateUniversalMorphism H u i =
      Limits.prod.lift (𝟙 base) u ≫ (H.morphismEquivalence.hom.app (Opposite.op base) a).val i := by
  have ha : a ≫ Limits.prod.lift (𝟙 H.homScheme) (baseMap H.homScheme ≫ u) =
      Limits.prod.lift (𝟙 base) u ≫ Limits.prod.map a (𝟙 L) := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.map_fst,
        Limits.prod.lift_fst_assoc, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, Limits.prod.lift_snd, Limits.prod.map_snd, Category.comp_id]
      rw [← Category.assoc, comp_baseMap]
      rfl
  unfold evaluateUniversalMorphism
  rw [← Category.assoc, ha, Category.assoc, universalMorphism_pullback]

/-- A morphism with both prescribed endpoints yields a point of the
fiber of one evaluation, and the other evaluation gives the free endpoint. -/
theorem exists_parameter_on_fixed_endpoint (u v : base ⟶ L) (x y : base ⟶ X)
    (f : L ⟶ X) (i : Fin n)
    (hf : Has.Core.HasGraphPolynomials L X n B P (T := base (S := S)) (fun _ => Limits.prod.snd ≫ f))
    (hu : u ≫ f = x) (hv : v ≫ f = y) :
    ∃ a : base ⟶ pullback (evaluateUniversalMorphism H v i) y,
      a ≫ pullback.fst (evaluateUniversalMorphism H v i) y ≫ evaluateUniversalMorphism H u i = x := by
  obtain ⟨c, hc⟩ := exists_morphism_parameter H (fun _ => Limits.prod.snd ≫ f) hf
  have he (w : base ⟶ L) : c ≫ evaluateUniversalMorphism H w i = w ≫ f := by
    rw [evaluateUniversalMorphism_at_parameter H c w i, ← universalMorphism_pullback H c i,
      hc i, Limits.prod.lift_snd_assoc]
  let a := pullback.lift c (𝟙 base) ((he v).trans (hv.trans (Category.id_comp y).symm))
  exact ⟨a, (pullback.lift_fst_assoc _ _ _ _).trans ((he u).trans hu)⟩

#print axioms exists_morphism_parameter
#print axioms evaluateUniversalMorphism_at_family
#print axioms evaluateUniversalMorphism_at_parameter
#print axioms exists_parameter_on_fixed_endpoint

end
end Mumford.Betti
