import OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

/-! Locally constant sections on a disjoint open cover form the product
of the actual sections on its members. -/

namespace Mumford.LocallyConstantDisjointCover

open Set Topology

noncomputable section

variable {X I : Type} [TopologicalSpace X] (Y : I → Type) [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, C(Y i,X)) (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hc : ∀ x : X, ∃ i, x ∈ range (e i))

private def pointIndex (x : X) : I := Classical.choose (hc x)
private def pointLift (x : X) : Y (pointIndex Y e hc x) := Classical.choose (Classical.choose_spec (hc x))

private theorem pointLift_spec (x : X) : e (pointIndex Y e hc x) (pointLift Y e hc x) = x :=
  Classical.choose_spec (Classical.choose_spec (hc x))

private def glueValue (a : ∀ i, LocallyConstant (Y i) ℂ) (x : X) : ℂ :=
  a (pointIndex Y e hc x) (pointLift Y e hc x)

include he hd in
private theorem glueValue_image (a : ∀ i, LocallyConstant (Y i) ℂ) (i : I) (y : Y i) :
    glueValue Y e hc a (e i y) = a i y := by
  generalize hx : e i y = x
  have hi : x ∈ range (e i) := ⟨y,hx⟩
  have hj : x ∈ range (e (pointIndex Y e hc x)) := ⟨pointLift Y e hc x,pointLift_spec Y e hc x⟩
  have h : i = pointIndex Y e hc x := by
    by_contra hne
    exact (Set.disjoint_left.mp (hd hne)) hi hj
  have heq : ∀ (j : I) (z : Y j), e j z = x → j = pointIndex Y e hc x →
      glueValue Y e hc a x = a j z := by
    intro j z hz h
    subst j
    have hzy := (he (pointIndex Y e hc x)).injective (hz.trans (pointLift_spec Y e hc x).symm)
    change a (pointIndex Y e hc x) (pointLift Y e hc x) = a (pointIndex Y e hc x) z
    rw [hzy]
  exact heq i y hx h

private def glue (a : ∀ i, LocallyConstant (Y i) ℂ) : LocallyConstant X ℂ :=
  ⟨glueValue Y e hc a, by
    intro s
    have h : glueValue Y e hc a ⁻¹' s = ⋃ i, e i '' ((a i) ⁻¹' s) := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨pointIndex Y e hc x,pointLift Y e hc x,hx,pointLift_spec Y e hc x⟩
      · intro hx
        obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
        rw [mem_preimage,glueValue_image Y e he hd hc]
        exact hy
    rw [h]
    exact isOpen_iUnion fun i => (he i).isOpenMap _ ((a i).isLocallyConstant s)⟩

def sectionsEquiv : LocallyConstant X ℂ ≃ₗ[ℂ] (∀ i, LocallyConstant (Y i) ℂ) where
  toFun a i := a.comap (e i)
  invFun := glue Y e he hd hc
  left_inv a := by
    apply LocallyConstant.ext
    intro x
    change a (e _ (pointLift Y e hc x)) = a x
    rw [pointLift_spec Y e hc]
  right_inv a := by
    funext i
    apply LocallyConstant.ext
    intro y
    exact glueValue_image Y e he hd hc a i y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sectionsEquiv_apply (a : LocallyConstant X ℂ) (i : I) :
    sectionsEquiv Y e he hd hc a i = a.comap (e i) := rfl

#print axioms sectionsEquiv

end
end Mumford.LocallyConstantDisjointCover
