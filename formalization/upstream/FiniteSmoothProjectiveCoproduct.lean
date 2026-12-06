import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.DisjointProjectiveBlocks
import OAI.AlgebraicGeometry.PELModuli.IntegralModel.DisjointClosedCoproduct
import OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective

/-! Finite coproducts of smooth projective complex schemes are again
smooth projective, with the actual coproduct over the base field. -/

namespace MumfordUpstream.FiniteSmoothProjectiveCoproduct

open AlgebraicGeometry CategoryTheory Limits Set
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.PELModuli.IntegralModel.DisjointClosedCoproduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private theorem exists_blockEmbeddings_fin (n : ℕ) (P : Fin n → SmoothProjectivePresentation) :
    ∃ (r : ℕ) (f : ∀ i, (P i).carrier ⟶ projectiveSpace r),
      (∀ i, IsClosedImmersion (f i)) ∧
      (∀ i, f i ≫ projectiveSpaceToBase r = (P i).structureMap) ∧
      (Pairwise fun i j => Disjoint (range (f i)) (range (f j))) := by
  induction n with
  | zero =>
    refine ⟨0, fun i => Fin.elim0 i, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨r,g,hg,hBase,hDis⟩ := ih (fun i => P i.succ)
    let m := (P 0).ambientDimension
    let l := DisjointProjectiveBlocks.left m r
    let k := DisjointProjectiveBlocks.right m r
    let f : ∀ i, (P i).carrier ⟶ projectiveSpace (m+r+1) :=
      Fin.cases ((P 0).embedding ≫ l) (fun i => g i ≫ k)
    have hf₀ : f 0 = (P 0).embedding ≫ l := rfl
    have hf₁ (i : Fin n) : f i.succ = g i ≫ k := rfl
    let : ∀ i, IsClosedImmersion (g i) := hg
    refine ⟨m+r+1, f, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hf₀]
        infer_instance
      · rw [hf₁]
        infer_instance
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hf₀,Category.assoc, DisjointProjectiveBlocks.left_over, (P 0).embedding_over]
      · rw [hf₁,Category.assoc, DisjointProjectiveBlocks.right_over, hBase]
    · intro i j hij
      have h₀ (a : Fin n) : Disjoint (range (f 0)) (range (f a.succ)) := by
        rw [hf₀,hf₁]
        change Disjoint (range (l ∘ (P 0).embedding)) (range (k ∘ g a))
        exact (DisjointProjectiveBlocks.ranges_disjoint m r).mono
          (range_comp_subset_range _ _) (range_comp_subset_range _ _)
      refine Fin.cases ?_ (fun i => ?_) i j hij
      · intro j
        refine Fin.cases ?_ (fun j _ => h₀ j) j
        exact fun h => (h rfl).elim
      · intro j
        refine Fin.cases (fun _ => (h₀ i).symm) (fun j hij' => ?_) j
        rw [hf₁,hf₁]
        change Disjoint (range (k ∘ g i)) (range (k ∘ g j))
        rw [range_comp,range_comp]
        rw [Set.disjoint_left]
        rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
        have h : y = x := k.isClosedEmbedding.injective hxy
        exact Set.disjoint_left.mp (hDis (fun e => hij' (congrArg Fin.succ e))) hx (h ▸ hy)

private theorem exists_blockEmbeddings {I : Type} [Fintype I] (P : I → SmoothProjectivePresentation) :
    ∃ (r : ℕ) (f : ∀ i, (P i).carrier ⟶ projectiveSpace r),
      (∀ i, IsClosedImmersion (f i)) ∧
      (∀ i, f i ≫ projectiveSpaceToBase r = (P i).structureMap) ∧
      (Pairwise fun i j => Disjoint (range (f i)) (range (f j))) := by
  let e := Fintype.equivFin I
  obtain ⟨r,f,hf,hP,hd⟩ := exists_blockEmbeddings_fin _ (fun i => P (e.symm i))
  let g (i : I) : (P i).carrier ⟶ projectiveSpace r :=
    eqToHom (congrArg (fun a => (P a).carrier) (e.symm_apply_apply i).symm) ≫ f (e i)
  refine ⟨r,g,?_,?_,?_⟩
  · intro i
    let : IsClosedImmersion (f (e i)) := hf (e i)
    dsimp [g]
    infer_instance
  · intro i
    have he (a b : I) (h : a = b) :
        eqToHom (congrArg (fun i => (P i).carrier) h) ≫ (P b).structureMap = (P a).structureMap := by
      subst b
      simp
    dsimp only [g]
    rw [Category.assoc,hP]
    exact he i (e.symm (e i)) (e.symm_apply_apply i).symm
  · intro i j hij
    have hr (i : I) : range (g i) ⊆ range (f (e i)) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨(eqToHom (congrArg (fun a => (P a).carrier) (e.symm_apply_apply i).symm) :
        (P i).carrier ⟶ (P (e.symm (e i))).carrier) x, rfl⟩
    exact (hd (e.injective.ne hij)).mono (hr i) (hr j)

/-- The projective presentation on the literal scheme coproduct. -/
def presentation {I : Type} [Fintype I] (P : I → SmoothProjectivePresentation) : SmoothProjectivePresentation := by
  let ex := exists_blockEmbeddings P
  let r := ex.choose
  let f := ex.choose_spec.choose
  let : ∀ i, IsClosedImmersion (f i) := ex.choose_spec.choose_spec.1
  exact {
    carrier := ∐ fun i => (P i).carrier
    structureMap := Sigma.desc fun i => (P i).structureMap
    projective := {
      ambientDimension := r
      embedding := Sigma.desc f
      closedImmersion := finite_disjoint_closed_sigmaDesc f ex.choose_spec.choose_spec.2.2
      over_base := by
        apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_comp_desc, ← Category.assoc,Sigma.ι_comp_desc]
        exact ex.choose_spec.choose_spec.2.1 i }
    smooth := IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) (fun i => (P i).smooth) }

def inclusion {I : Type} [Fintype I] (P : I → SmoothProjectivePresentation) (i : I) :
    (P i).toOver ⟶ (presentation P).toOver :=
  Over.homMk (Sigma.ι (fun i => (P i).carrier) i) (Sigma.ι_comp_desc (fun i => (P i).structureMap) i)

def desc {I : Type} [Fintype I] (P : I → SmoothProjectivePresentation)
    {Y : Over complexBase} (f : ∀ i, (P i).toOver ⟶ Y) : (presentation P).toOver ⟶ Y := by
  refine Over.homMk (Sigma.desc fun i => (f i).left) ?_
  change Sigma.desc (fun i => (f i).left) ≫ Y.hom = Sigma.desc (fun i => (P i).structureMap)
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  exact (f i).w

@[reassoc, simp]
theorem inclusion_desc {I : Type} [Fintype I] (P : I → SmoothProjectivePresentation)
    {Y : Over complexBase} (f : ∀ i, (P i).toOver ⟶ Y) (i : I) : inclusion P i ≫ desc P f = f i := by
  apply Over.OverMorphism.ext
  exact Sigma.ι_comp_desc (fun i => (f i).left) i

theorem hom_ext {I : Type} [Fintype I] (P : I → SmoothProjectivePresentation)
    {Y : Over complexBase} {f g : (presentation P).toOver ⟶ Y}
    (h : ∀ i, inclusion P i ≫ f = inclusion P i ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply Sigma.hom_ext
  intro i
  exact congrArg Over.Hom.left (h i)

#print axioms presentation
#print axioms inclusion_desc

end
end MumfordUpstream.FiniteSmoothProjectiveCoproduct
