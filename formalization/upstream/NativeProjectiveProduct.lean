import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed
import OAI.AlgebraicGeometry.CycleClass.Thom.Integral.ProductModels
import OAI.AlgebraicGeometry.Cycles.Functoriality.SupportClass
import OAI.AlgebraicTopology.Kunneth.Add

/-! The integral projective product, its dimension, and its complex points. -/

namespace Mumford.GeometricCorrespondences

open CategoryTheory CategoryTheory.Limits OAI.AlgebraicGeometry OAI.AlgebraicTopology
open CartesianMonoidalCategory
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The Segre presentation of the actual projective product over ℂ. -/
abbrev nativeProduct (X Y : Variety) : Variety :=
  Albanese.Construction.SegreClosed.tensorIntegralProjectiveVariety X Y

abbrev nativeProductFst (X Y : Variety) : (nativeProduct X Y).toOver ⟶ X.toOver :=
  fst X.toOver Y.toOver

abbrev nativeProductSnd (X Y : Variety) : (nativeProduct X Y).toOver ⟶ Y.toOver :=
  snd X.toOver Y.toOver

abbrev nativeProductLimit (X Y : Variety) :
    IsLimit (BinaryFan.mk (nativeProductFst X Y) (nativeProductSnd X Y)) :=
  tensorProductIsBinaryProduct X.toOver Y.toOver

theorem nativeProduct_dim (X Y : Variety) :
    (nativeProduct X Y).complexDimension = X.complexDimension + Y.complexDimension :=
  CycleClass.Thom.Integral.ProductModels.Constructions.integralProduct_complexDimension X Y (nativeProduct X Y)
    (nativeProductFst X Y) (nativeProductSnd X Y) (nativeProductLimit X Y) 0 0
    (Cycles.Functoriality.Support.Construction.fullCycleSupport X)
    (Cycles.Functoriality.Support.Construction.fullCycleSupport Y)

/-- The native product is path-connected whenever both factors are. This
also applies to a projective product presented by a different scheme model. -/
theorem projectiveProduct_pathConnected {X Y P : Variety} [PathConnectedSpace X.analyticSpace]
    [PathConnectedSpace Y.analyticSpace] (f : P.toOver ⟶ X.toOver) (g : P.toOver ⟶ Y.toOver)
    (hprod : IsLimit (BinaryFan.mk f g)) : PathConnectedSpace P.analyticSpace := by
  let e := Kunneth.Add.Construction.productPointHomeomorph
    (X := X.presentation) (Y := Y.presentation) (Z := P.presentation) f g hprod
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- Complex points of the Segre product with their actual product topology. -/
def nativeProductPointIso (X Y : Variety) :
    TopCat.of (X.analyticSpace × Y.analyticSpace) ≅ TopCat.of (nativeProduct X Y).analyticSpace :=
  (Kunneth.Add.Construction.productPointIso
    (X := X.presentation) (Y := Y.presentation) (Z := (nativeProduct X Y).presentation)
    (nativeProductFst X Y) (nativeProductSnd X Y) (nativeProductLimit X Y)).symm

theorem nativeProductPointIso_fst (X Y : Variety) :
    (nativeProductPointIso X Y).hom ≫ Mumford.Betti.pointsMap (nativeProductFst X Y) =
      TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace) := by
  let e := (nativeProductPointIso X Y).symm
  have h : e.hom ≫ TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace) =
      Mumford.Betti.pointsMap (nativeProductFst X Y) :=
    Kunneth.Add.Construction.productPointIso_fst _ _ (nativeProductLimit X Y)
  change e.inv ≫ _ = _
  rw [← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

theorem nativeProductPointIso_snd (X Y : Variety) :
    (nativeProductPointIso X Y).hom ≫ Mumford.Betti.pointsMap (nativeProductSnd X Y) =
      TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace) := by
  let e := (nativeProductPointIso X Y).symm
  have h : e.hom ≫ TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace) =
      Mumford.Betti.pointsMap (nativeProductSnd X Y) :=
    Kunneth.Add.Construction.productPointIso_snd _ _ (nativeProductLimit X Y)
  change e.inv ≫ _ = _
  rw [← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

end

end Mumford.GeometricCorrespondences
