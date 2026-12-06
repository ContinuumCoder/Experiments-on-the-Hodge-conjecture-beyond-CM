import MumfordUpstream.SheafCochainChartGluing

/-! Injectivity and closure under d descend through an isomorphism of
source sections and an injective restriction of target sections. -/

namespace MumfordUpstream.SheafCochainChartGluing

open CategoryTheory TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := X.Sheaf Ab

variable {X Z : TopCat.{0}} {K : CochainComplex (Sh X) ℕ} {K' : CochainComplex (Sh Z) ℕ}
  {L : ℕ → Sh X} {L' : ℕ → Sh Z}
  (m : ∀ n, L n ⟶ K.X n) (m' : ∀ n, L' n ⟶ K'.X n)
  (U : Opens X) (V : Opens Z)

private abbrev S (U : Opens X) (F : ℕ → Sh X) (n : ℕ) :=
  (F n).presheaf.obj (op U)

variable (n : ℕ) (a : S U L n ≃ S V L' n)
  (b : S U K.X n → S V K'.X n)
  (comm : ∀ v : S U L n, b ((m n).hom.app (op U) v) = (m' n).hom.app (op V) (a v))

include comm in
theorem sections_injective_of_chartComparison
    (h : Function.Injective ((m' n).hom.app (op V))) :
    Function.Injective ((m n).hom.app (op U)) :=
  fun _ _ he => a.injective (h ((comm _).symm.trans ((congrArg b he).trans (comm _))))

include comm in
theorem derivative_mem_image_of_chartComparison
    (a' : S U L (n+1) ≃ S V L' (n+1)) (b' : S U K.X (n+1) → S V K'.X (n+1))
    (hb' : Function.Injective b')
    (comm' : ∀ w : S U L (n+1),
      b' ((m (n+1)).hom.app (op U) w) = (m' (n+1)).hom.app (op V) (a' w))
    (hd : ∀ w : S U K.X n, b' ((K.d n (n+1)).hom.app (op U) w) =
      (K'.d n (n+1)).hom.app (op V) (b w))
    (v : S U L n)
    (h : ∃ w : S V L' (n+1), (m' (n+1)).hom.app (op V) w =
      (K'.d n (n+1)).hom.app (op V) ((m' n).hom.app (op V) (a v))) :
    ∃ w : S U L (n+1), (m (n+1)).hom.app (op U) w =
      (K.d n (n+1)).hom.app (op U) ((m n).hom.app (op U) v) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨a'.symm w,hb' ?_⟩
  exact (comm' _).trans ((congrArg ((m' (n+1)).hom.app (op V)) (a'.apply_symm_apply w)).trans
    (hw.trans ((congrArg ((K'.d n (n+1)).hom.app (op V)) (comm v).symm).trans
      (hd ((m n).hom.app (op U) v)).symm)))

#print axioms sections_injective_of_chartComparison
#print axioms derivative_mem_image_of_chartComparison

end
end MumfordUpstream.SheafCochainChartGluing

