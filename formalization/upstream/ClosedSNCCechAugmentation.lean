import MumfordUpstream.ClosedSNCConstantCoface
import MumfordUpstream.ClosedUnionCechResolution
import MumfordUpstream.QuasiIsoAugmentedColumn
import MumfordUpstream.ClosedCechTotalComparison
import MumfordUpstream.SmallSheafCoproducts

/-! The actual closed Čech rows augment the individual smooth de Rham
columns of the simple normal crossings boundary. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Opposite Set TopologicalSpace Topology
open Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Component
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open Mumford.ClosedCechLocalSections Mumford.ClosedCechSheafRows
open Mumford.ClosedCechCoface
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open _root_.AlgebraicTopology.AlternatingCofaceMapComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev PT (W : Variety) := schemeComplexPointsFunctor.obj W.toOver
private abbrev single (X : TopCat.{0}) := CochainComplex.single₀ (FormSheaves X)

local instance {X : TopCat.{0}} : HasCoproducts.{0} (FormSheaves X) :=
  Mumford.SmallSheafCoproducts.complex X

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

private theorem cechAugmentation_natural (m n : ℕ) (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (D.cechColumnAugmentation m).f 0 ≫ (D.deRhamCoface f).f 0 =
      coface D.closedComponent f.toOrderHom ≫ (D.cechColumnAugmentation n).f 0 := by
  apply D.deRhamTerm_hom_ext
  intro t
  apply columnDegree_hom_ext
  intro i
  let s := t ∘ f.toOrderHom
  let p := D.tupleAmbient t
  let q := D.tupleAmbient s
  let b := D.tupleFace f t
  let hb := D.tupleFace_ambient f t
  have hface : (D.deRhamCoface f).f 0 ≫ D.deRhamTermProjection (.mk n) 0 t =
      D.deRhamTermProjection (.mk m) 0 s ≫ (columnPullback b p q hb).f 0 :=
    congrArg (fun a : D.deRhamTerm (.mk m) ⟶ column p => a.f 0) (D.deRhamCoface_π f t)
  calc
    _ = ((D.cechColumnAugmentation m).f 0 ≫ D.deRhamTermProjection (.mk m) 0 s) ≫
        ((columnPullback b p q hb).f 0 ≫ columnProjection p 0 i) := by
      simp only [Category.assoc]
      rw [← Category.assoc ((D.deRhamCoface f).f 0) (D.deRhamTermProjection (.mk n) 0 t)
        (columnProjection p 0 i),hface,Category.assoc]
    _ = D.cechComponentPart m s (imageComponent b i) ≫ componentConstantPullback b p q hb i ≫
        (componentAugmentation p i).f 0 := by
      rw [D.cechColumnAugmentation_zero_π]
      simp only [Category.assoc,CompactSNCBoundary.cechComponentPart]
      exact congrArg (fun a => (D.cechConstantsIso m).hom ≫
        Pi.π (fun v : D.Tuple (.mk m) => constantsColumn (D.tupleAmbient v)) s ≫ a)
        (columnAugmentation_pullback_π b p q hb i)
    _ = coface D.closedComponent f.toOrderHom ≫ D.cechComponentPart n t i ≫
        (componentAugmentation p i).f 0 := by
      rw [← Category.assoc,D.cechComponentPart_natural,Category.assoc]
    _ = _ := by
      symm
      let g := coface D.closedComponent f.toOrderHom
      let v := (D.cechColumnAugmentation n).f 0
      let P := D.deRhamTermProjection (.mk n) 0 t
      let Q := columnProjection p 0 i
      have hd : (v ≫ P) ≫ Q = D.cechComponentPart n t i ≫ (componentAugmentation p i).f 0 := by
        change ((D.cechColumnAugmentation n).f 0 ≫ D.deRhamTermProjection (.mk n) 0 t) ≫ Q = _
        rw [D.cechColumnAugmentation_zero_π]
        simp only [Category.assoc,CompactSNCBoundary.cechComponentPart]
        exact congrArg (fun a => (D.cechConstantsIso n).hom ≫
          Pi.π (fun v : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient v)) t ≫ a)
          (columnAugmentation_zero_π p i)
      change (g ≫ v) ≫ P ≫ Q = _
      calc
        _ = g ≫ ((v ≫ P) ≫ Q) :=
          (Category.assoc g v (P ≫ Q)).trans (congrArg (g ≫ ·) (Category.assoc v P Q).symm)
        _ = _ := congrArg (g ≫ ·) hd

private theorem componentPointsMap_isClosed {n : SimplexCategory} (t : D.Tuple n)
    (i : irreducibleComponents (D.tupleStratum t).carrier) :
    IsClosedEmbedding (componentPointsMap (D.tupleAmbient t) i) := by
  let : IsClosedImmersion (D.tupleAmbient t).left :=
    inferInstanceAs (IsClosedImmersion (D.intersectionIdeal (D.tupleSupport t)).subschemeι)
  let : IsClosedImmersion (Image.inclusion (D.tupleStratum t) i).left :=
    inferInstanceAs (IsClosedImmersion ((D.tupleStratum t).componentInclusion i))
  let : IsClosedImmersion (Image.inclusion (D.tupleStratum t) i ≫ D.tupleAmbient t).left :=
    inferInstanceAs (IsClosedImmersion ((Image.inclusion (D.tupleStratum t) i).left ≫ (D.tupleAmbient t).left))
  exact schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion
    (Image.inclusion (D.tupleStratum t) i ≫ D.tupleAmbient t)

theorem CompactSNCBoundary.cechColumnAugmentation_quasiIso (n : ℕ) :
    QuasiIso (D.cechColumnAugmentation n) := by
  let : PreservesLimit (Discrete.functor (fun t : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient t)))
      (single (PT W)) := preservesProduct_of_preservesBiproduct _
  let : ∀ t : D.Tuple (.mk n), QuasiIso (columnAugmentation (D.tupleAmbient t)) := fun t =>
    columnAugmentation_quasiIso (D.tupleAmbient t) (componentPointsMap_isClosed D t)
  let : QuasiIso (Limits.Pi.map (fun t : D.Tuple (.mk n) => columnAugmentation (D.tupleAmbient t))) :=
    quasiIso_piMap _
  unfold CompactSNCBoundary.cechColumnAugmentation
  exact quasiIso_comp _ _

private abbrev hShape := ComplexShape.up ℕ
private abbrev closedCech := Mumford.ClosedCechResolution.complex D.closedComponent
private abbrev edgeMap (n : ℕ) := (D.cechColumnAugmentation n).f 0

private theorem edgeMap_natural (p q : ℕ) (h : hShape.Rel p q) :
    edgeMap D p ≫ (D.deRhamBicomplex.d p q).f 0 = (closedCech D).d p q ≫ edgeMap D q := by
  change p+1 = q at h
  subst q
  have ht : D.deRhamBicomplex.d p (p+1) = objD D.deRhamColumns p :=
    CochainComplex.of_d (fun n => D.deRhamColumns.obj (SimplexCategory.mk n)) (objD D.deRhamColumns) p
  rw [ht,Mumford.ClosedCechResolution.complex_d,differential_eq_sum]
  let F := HomologicalComplex.eval (FormSheaves (PT W)) hShape 0
  change edgeMap D p ≫ F.map (objD D.deRhamColumns p) =
    (∑ k : Fin (p+2), (-1 : ℤ)^k.val • coface D.closedComponent k.succAbove) ≫ edgeMap D (p+1)
  simp only [objD,Functor.map_sum,Functor.map_zsmul,Preadditive.comp_sum,Preadditive.sum_comp,
    Preadditive.comp_zsmul,Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun u => ((-1 : ℤ)^k.val) • u)
    (cechAugmentation_natural D p (p+1) (SimplexCategory.δ k))

private theorem edgeMap_d_zero (p : ℕ) : edgeMap D p ≫ (D.deRhamBicomplex.X p).d 0 1 = 0 :=
  Mumford.QuasiIsoAugmentedColumn.augmentation_d_zero (D.cechColumnAugmentation p)

abbrev CompactSNCBoundary.closedCechEdge :=
  Mumford.ClosedCechTotalComparison.edge D.deRhamBicomplex (closedCech D) (edgeMap D)
    (edgeMap_natural D) (edgeMap_d_zero D)

theorem CompactSNCBoundary.closedCechEdge_quasiIso : QuasiIso D.closedCechEdge := by
  let : ∀ p, QuasiIso (D.cechColumnAugmentation p) := D.cechColumnAugmentation_quasiIso
  exact Mumford.ClosedCechTotalComparison.edge_quasiIso D.deRhamBicomplex (closedCech D)
    (edgeMap D) (edgeMap_natural D) (edgeMap_d_zero D)
    (fun p => Mumford.QuasiIsoAugmentedColumn.augmentation_exact (D.cechColumnAugmentation p))
    (fun p => Mumford.QuasiIsoAugmentedColumn.augmentation_mono (D.cechColumnAugmentation p))
    (fun p q => Mumford.QuasiIsoAugmentedColumn.positive_exact (D.cechColumnAugmentation p) q)

def CompactSNCBoundary.closedCechTotalAugmentation :
    (single (PT W)).obj (Mumford.ClosedUnionCechResolution.unionConstants D.closedComponent) ⟶
      D.deRhamBicomplex.total hShape :=
  Mumford.ClosedUnionCechResolution.augmentation D.closedComponent ≫ D.closedCechEdge

theorem CompactSNCBoundary.closedCechTotalAugmentation_zero :
    D.closedCechTotalAugmentation.f 0 =
      Mumford.ClosedUnionCechResolution.restrictionRow D.closedComponent ≫
        (D.cechColumnAugmentation 0).f 0 ≫ D.deRhamBicomplex.ιTotal hShape 0 0 0 rfl := by
  unfold CompactSNCBoundary.closedCechTotalAugmentation Mumford.ClosedUnionCechResolution.augmentation
  rw [HomologicalComplex.comp_f, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

theorem CompactSNCBoundary.closedCechTotalAugmentation_quasiIso :
    QuasiIso D.closedCechTotalAugmentation := by
  let : QuasiIso (Mumford.ClosedUnionCechResolution.augmentation D.closedComponent) :=
    Mumford.ClosedUnionCechResolution.augmentation_quasiIso _ D.closedComponent_isClosed
  let : QuasiIso D.closedCechEdge := D.closedCechEdge_quasiIso
  exact quasiIso_comp _ _

#print axioms CompactSNCBoundary.cechColumnAugmentation_quasiIso
#print axioms CompactSNCBoundary.closedCechTotalAugmentation_quasiIso

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
