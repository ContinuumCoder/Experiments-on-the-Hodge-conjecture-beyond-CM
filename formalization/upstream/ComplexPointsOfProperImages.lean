import MumfordUpstream.SurjectiveComplexPoints
import MumfordUpstream.SupportedPushforward

/-! Comparing the scheme image of a proper cover with its complex-point image. -/

namespace MumfordUpstream.SurjectiveComplexPoints

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.Betti OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev complexBase := OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev CS := Over complexBase

/-- Membership in the scheme image of a finite-type morphism is enough
to lift a complex point along that morphism. -/
theorem complexPoint_mem_image_iff {A B : CS} (f : A ⟶ B) [LocallyOfFiniteType f.left]
    (x : schemeComplexPoints B) :
    x ∈ range (schemeComplexPoints.map f) ↔ x.underlying ∈ range f.left := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.underlying,rfl⟩
  · intro hx
    let F := pullback f.left x.left
    let a := pullback.fst f.left x.left
    let b := pullback.snd f.left x.left
    have hImage : range b = x.left ⁻¹' range f.left := Scheme.Pullback.range_snd f.left x.left
    obtain ⟨p,hp⟩ : (⊥ : PrimeSpectrum ℂ) ∈ range b := hImage.symm ▸ hx
    let V : CS := Over.mk b
    let Z : CS := Over.mk (𝟙 complexBase)
    let v : V ⟶ Z := Over.homMk b (Category.comp_id b)
    let : LocallyOfFiniteType v.left := inferInstanceAs (LocallyOfFiniteType b)
    let : Subsingleton Z.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    have hV : Function.Surjective v.left := fun z => ⟨p,Subsingleton.elim _ _⟩
    let z₀ : schemeComplexPoints Z := Over.homMk (𝟙 complexBase) (Category.id_comp _)
    obtain ⟨z,hz⟩ := schemeComplexPoints_map_surjective v hV z₀
    have hz' : z.left ≫ b = 𝟙 complexBase := congrArg Over.Hom.left hz
    have ha : a ≫ A.hom = b := by
      rw [← f.w,← Category.assoc,pullback.condition,Category.assoc,x.w]
      exact Category.comp_id _
    let u : schemeComplexPoints A := Over.homMk (z.left ≫ a) (by
      change (z.left ≫ a) ≫ A.hom = 𝟙 complexBase
      rw [Category.assoc,ha,hz'])
    refine ⟨u,Over.OverMorphism.ext ?_⟩
    change (z.left ≫ a) ≫ f.left = x.left
    rw [Category.assoc,pullback.condition,← Category.assoc,hz']
    exact Category.id_comp _

/-- The complement of the scheme images of a finite proper cover has as
its complex points exactly the complement of the images of the cover. -/
theorem properCover_open_points {k : ℕ} (X : Variety) (E : Fin k → Variety)
    (j : ∀ i, (E i).toOver ⟶ X.toOver) (hProper : ∀ i, IsProper (j i).left) :
    ∃ (O : X.toOver.left.Opens)
      (ι : Over.mk (O.ι ≫ X.toOver.hom) ⟶ X.toOver),
      ι.left = O.ι ∧ IsOpenImmersion ι.left ∧ (∀ x, x ∈ O ↔ x ∉ ⋃ i, range (j i).left) ∧
      (range (schemeComplexPoints.map ι))ᶜ = ⋃ i, range (pointsMap (j i)) := by
  let : ∀ i, IsProper (j i).left := hProper
  have hClosed : IsClosed (⋃ i, range (j i).left) := isClosed_iUnion_of_finite fun i => by
    rw [← image_univ]
    exact (j i).left.isClosedMap _ isClosed_univ
  let O : X.toOver.left.Opens := ⟨(⋃ i, range (j i).left)ᶜ,hClosed.isOpen_compl⟩
  let ι : Over.mk (O.ι ≫ X.toOver.hom) ⟶ X.toOver := Over.homMk O.ι rfl
  let : IsOpenImmersion ι.left := inferInstanceAs (IsOpenImmersion O.ι)
  refine ⟨O,ι,rfl,inferInstance,fun _ => Iff.rfl,?_⟩
  ext x
  change x ∉ range (schemeComplexPoints.map ι) ↔ x ∈ ⋃ i, range (schemeComplexPoints.map (j i))
  rw [complexPoint_mem_image_iff ι,show range ι.left = (O : Set X.toOver.left) from Scheme.Opens.range_ι O]
  change ¬ (x.underlying ∉ ⋃ i, range (j i).left) ↔ _
  simp only [not_not,mem_iUnion,complexPoint_mem_image_iff]

#print axioms complexPoint_mem_image_iff
#print axioms properCover_open_points

end
end MumfordUpstream.SurjectiveComplexPoints
