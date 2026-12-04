import MumfordUpstream.NativeGradedProductKernels

/-! # The actual product geometry of exterior correspondence kernels -/

namespace Mumford.GeometricCorrespondences.Correspondence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.AlgebraicGeometry
open CartesianMonoidalCategory
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X₁ X₂ Y₁ Y₂ : Variety} {p₁ p₂ q₁ q₂ : ℕ}

/-- The rearranged product of the two kernels is the actual product of the
two sources with the two targets. -/
def exteriorProductIsLimit (F : Correspondence X₁ Y₁ p₁ q₁) (G : Correspondence X₂ Y₂ p₂ q₂) :
    IsLimit (BinaryFan.mk (productFirst F G) (productSecond F G)) := by
  let L (s : BinaryFan (nativeProduct X₁ X₂).toOver (nativeProduct Y₁ Y₂).toOver) :
      s.pt ⟶ (nativeProduct F.product G.product).toOver :=
    lift (BinaryFan.IsLimit.lift F.isProduct (s.fst ≫ nativeProductFst X₁ X₂) (s.snd ≫ nativeProductFst Y₁ Y₂))
      (BinaryFan.IsLimit.lift G.isProduct (s.fst ≫ nativeProductSnd X₁ X₂) (s.snd ≫ nativeProductSnd Y₁ Y₂))
  have hLf (s : BinaryFan (nativeProduct X₁ X₂).toOver (nativeProduct Y₁ Y₂).toOver) :
      L s ≫ productFirst F G = s.fst := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [L, productFirst, nativeProductFst]
      exact BinaryFan.IsLimit.lift_fst F.isProduct _ _
    · simp [L, productFirst, nativeProductSnd]
      exact BinaryFan.IsLimit.lift_fst G.isProduct _ _
  have hLg (s : BinaryFan (nativeProduct X₁ X₂).toOver (nativeProduct Y₁ Y₂).toOver) :
      L s ≫ productSecond F G = s.snd := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [L, productSecond, nativeProductFst]
      exact BinaryFan.IsLimit.lift_snd F.isProduct _ _
    · simp [L, productSecond, nativeProductSnd]
      exact BinaryFan.IsLimit.lift_snd G.isProduct _ _
  apply BinaryFan.isLimitMk L hLf hLg
  intro s f hf hg
  have hx := hf.trans (hLf s).symm
  have hy := hg.trans (hLg s).symm
  apply CartesianMonoidalCategory.hom_ext
  · apply BinaryFan.IsLimit.hom_ext F.isProduct
    · simpa only [productFirst, nativeProductFst, Category.assoc, lift_fst, BinaryFan.mk_fst] using
        congrArg (fun m => m ≫ nativeProductFst X₁ X₂) hx
    · simpa only [productSecond, nativeProductFst, Category.assoc, lift_fst, BinaryFan.mk_snd] using
        congrArg (fun m => m ≫ nativeProductFst Y₁ Y₂) hy
  · apply BinaryFan.IsLimit.hom_ext G.isProduct
    · simpa only [productFirst, nativeProductSnd, Category.assoc, lift_snd, BinaryFan.mk_fst] using
        congrArg (fun m => m ≫ nativeProductSnd X₁ X₂) hx
    · simpa only [productSecond, nativeProductSnd, Category.assoc, lift_snd, BinaryFan.mk_snd] using
        congrArg (fun m => m ≫ nativeProductSnd Y₁ Y₂) hy

private theorem map_isProper {X Y : Variety} (f : X.toOver ⟶ Y.toOver) : IsProper f.left := by
  have hp : IsProper (f.left ≫ Y.structureMap) := by
    rw [show f.left ≫ Y.structureMap = X.structureMap from f.w]
    exact X.presentation.isProper
  exact @IsProper.of_comp _ _ _ f.left Y.structureMap hp Y.presentation.isProper.toIsSeparated

/-- Package the normalized cycle on the actual rearranged product in any
compatible even bidegree. -/
def exteriorProductWithKernel (F : Correspondence X₁ Y₁ p₁ q₁) (G : Correspondence X₂ Y₂ p₂ q₂)
    (p q : ℕ)
    (h : F.codimension + G.codimension + p + (nativeProduct Y₁ Y₂).complexDimension =
      q + (nativeProduct F.product G.product).complexDimension)
    (z : RationalDimensionCycle (nativeProduct F.product G.product) (F.codimension + G.codimension)) :
    Correspondence (nativeProduct X₁ X₂) (nativeProduct Y₁ Y₂) p q where
  product := nativeProduct F.product G.product
  first := productFirst F G
  second := productSecond F G
  isProduct := exteriorProductIsLimit F G
  proper := map_isProper (productSecond F G)
  codimension := F.codimension + G.codimension
  degreeEquation := h
  cycle := z

#print axioms exteriorProductIsLimit
#print axioms exteriorProductWithKernel

end

end Mumford.GeometricCorrespondences.Correspondence
