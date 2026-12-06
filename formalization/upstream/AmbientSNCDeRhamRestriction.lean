import MumfordUpstream.ClosedSNCColumnConstants
import MumfordUpstream.ClosedSNCGlobalTotal
import MumfordUpstream.ClosedCechTotalPrimitive
import MumfordUpstream.SNCClosedBoundarySets
import MumfordUpstream.ClosedUnionCechResolution
import MumfordUpstream.SmallSheafCoproducts

/-! Restriction from the compact ambient de Rham resolution to the
total complex of its actual closed normal-crossing strata. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex₂
open Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantPullbackNormalization
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.Analysis.DifferentialForms.Manifold
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open _root_.AlgebraicTopology.AlternatingCofaceMapComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev c := ComplexShape.up ℕ
private abbrev PT (W : Variety) := schemeComplexPointsFunctor.obj W.toOver

local instance {X : TopCat.{0}} : HasCoproducts.{0} (FormSheaves X) :=
  Mumford.SmallSheafCoproducts.complex X

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

def CompactSNCBoundary.ambientToTerm (n : SimplexCategory) : ambientDeRham W ⟶ D.deRhamTerm n :=
  Pi.lift fun t => ambientRestriction (D.tupleAmbient t)

@[simp, reassoc]
theorem CompactSNCBoundary.ambientToTerm_π (n : SimplexCategory) (t : D.Tuple n) :
    D.ambientToTerm n ≫ Pi.π (fun s : D.Tuple n => column (D.tupleAmbient s)) t =
      ambientRestriction (D.tupleAmbient t) :=
  Pi.lift_comp_π _ _

private theorem ambientToTerm_coface {m n : SimplexCategory} (f : m ⟶ n) :
    D.ambientToTerm m ≫ D.deRhamCoface f = D.ambientToTerm n := by
  apply Pi.hom_ext
  intro t
  rw [Category.assoc,D.deRhamCoface_π,← Category.assoc,D.ambientToTerm_π,D.ambientToTerm_π]
  exact ambientRestriction_pullback (D.tupleFace f t) (D.tupleAmbient t) (D.tupleAmbient (t ∘ f.toOrderHom))
    (D.tupleFace_ambient f t)

private theorem ambientToZero_horizontal : D.ambientToTerm (.mk 0) ≫ D.deRhamBicomplex.d 0 1 = 0 := by
  have hT : D.deRhamBicomplex.d 0 1 = objD D.deRhamColumns 0 :=
    CochainComplex.of_d (fun n => D.deRhamColumns.obj (SimplexCategory.mk n)) (objD D.deRhamColumns) 0
  rw [hT]
  simp only [objD,Preadditive.comp_sum,Preadditive.comp_zsmul]
  have hS (a : Fin (0+2) → (ambientDeRham W ⟶ D.deRhamTerm (.mk 1))) :
      (∑ k, a k) = a 0 + a 1 := Fin.sum_univ_two a
  rw [hS]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_one_zsmul]
  rw [show D.deRhamColumns.δ (0 : Fin (0+2)) = D.deRhamCoface (SimplexCategory.δ 0) from rfl,
    show D.deRhamColumns.δ (1 : Fin (0+2)) = D.deRhamCoface (SimplexCategory.δ 1) from rfl,
    ambientToTerm_coface,ambientToTerm_coface,add_neg_cancel]

def CompactSNCBoundary.ambientDeRhamRestriction :
    ambientDeRham W ⟶ D.closedFormTotal where
  f n := (D.ambientToTerm (.mk 0)).f n ≫ D.deRhamBicomplex.ιTotal c 0 n n (Nat.zero_add _)
  comm' n k h := by
    change n+1 = k at h
    subst k
    have hz : (D.ambientToTerm (.mk 0)).f n ≫ (D.deRhamBicomplex.d 0 1).f n = 0 := by
      have h := congrArg (fun a : ambientDeRham W ⟶ D.deRhamTerm (.mk 1) => a.f n)
        (ambientToZero_horizontal D)
      simpa only [HomologicalComplex.comp_f,HomologicalComplex.zero_f] using h
    change ((D.ambientToTerm (.mk 0)).f n ≫ D.deRhamBicomplex.ιTotal c 0 n n _) ≫
        (D.deRhamBicomplex.total c).d n (n+1) =
      (ambientDeRham W).d n (n+1) ≫
        (D.ambientToTerm (.mk 0)).f (n+1) ≫ D.deRhamBicomplex.ιTotal c 0 (n+1) (n+1) _
    let i := D.deRhamBicomplex.ιTotal c 0 (n+1) (n+1) (Nat.zero_add _)
    calc
      _ = ((D.ambientToTerm (.mk 0)).f n ≫ (D.deRhamBicomplex.X 0).d n (n+1)) ≫ i :=
        Mumford.ClosedCechTotalPrimitive.compatible_primitive_total
          D.deRhamBicomplex n ((D.ambientToTerm (.mk 0)).f n) hz
      _ = _ :=
        (congrArg (· ≫ i) ((D.ambientToTerm (.mk 0)).comm n (n+1))).trans (Category.assoc _ _ _)

theorem CompactSNCBoundary.restrictConstant_component (t : D.Tuple (.mk 0))
    (i : irreducibleComponents (D.tupleStratum t).carrier) :
    Mumford.ClosedConstantExtension.restriction D.closedUnion ≫
      Mumford.ClosedUnionCechResolution.restrictionRow D.closedComponent ≫ D.cechComponentPart 0 t i =
    locallyConstantDirectImage (componentPointsMap (D.tupleAmbient t) i) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let r := Mumford.ClosedConstantExtension.restriction D.closedUnion
  let c := Mumford.ClosedUnionCechResolution.restrictionRow D.closedComponent
  change ((D.cechComponentPart 0 t i).hom.app O).hom ((c.hom.app O).hom ((r.hom.app O).hom a)) = _
  rw [D.cechComponentPart_apply]
  apply LocallyConstant.ext
  intro x
  rfl

theorem CompactSNCBoundary.ambientDeRhamRestriction_form (n : ℕ)
    (β : Algebra.SmoothManifoldForm W.analyticModel W.analyticSpace n) :
    ambientFormHom W n β ≫ D.ambientDeRhamRestriction.f n =
      D.deRhamTermLift (.mk 0) n
        (fun t => columnFormHom (D.tupleAmbient t) n (ambientComponentForms (D.tupleAmbient t) n β)) ≫
        D.deRhamBicomplex.ιTotal c 0 n n (Nat.zero_add _) := by
  rw [show D.ambientDeRhamRestriction.f n = (D.ambientToTerm (.mk 0)).f n ≫
    D.deRhamBicomplex.ιTotal c 0 n n (Nat.zero_add _) from rfl,← Category.assoc]
  congr 1
  apply D.deRhamTerm_hom_ext
  intro t
  have h := congrArg (fun a : ambientDeRham W ⟶ column (D.tupleAmbient t) => a.f n)
    (D.ambientToTerm_π (.mk 0) t)
  change (D.ambientToTerm (.mk 0)).f n ≫ D.deRhamTermProjection (.mk 0) n t =
    (ambientRestriction (D.tupleAmbient t)).f n at h
  rw [Category.assoc,h,D.deRhamTermLift_projection,ambientRestriction_form]

theorem CompactSNCBoundary.ambientToZero_constant :
    LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf W.analyticModel W.analyticSpace ≫
      (D.ambientToTerm (.mk 0)).f 0 =
    Mumford.ClosedConstantExtension.restriction D.closedUnion ≫
      Mumford.ClosedUnionCechResolution.restrictionRow D.closedComponent ≫
        (D.cechColumnAugmentation 0).f 0 := by
  apply D.deRhamTerm_hom_ext
  intro t
  apply columnDegree_hom_ext
  intro i
  have h := congrArg
    (fun a : ambientDeRham W ⟶ column (D.tupleAmbient t) => a.f 0)
    (D.ambientToTerm_π (.mk 0) t)
  change (D.ambientToTerm (.mk 0)).f 0 ≫ D.deRhamTermProjection (.mk 0) 0 t =
    (ambientRestriction (D.tupleAmbient t)).f 0 at h
  let a := LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf W.analyticModel W.analyticSpace
  let b := (D.ambientToTerm (.mk 0)).f 0
  let p := D.deRhamTermProjection (.mk 0) 0 t
  let q := columnProjection (D.tupleAmbient t) 0 i
  let r := Mumford.ClosedConstantExtension.restriction D.closedUnion
  let s := Mumford.ClosedUnionCechResolution.restrictionRow D.closedComponent
  let g := (D.cechColumnAugmentation 0).f 0
  let j := (componentAugmentation (D.tupleAmbient t) i).f 0
  have hg : (g ≫ p) ≫ q = D.cechComponentPart 0 t i ≫ j := by
    change ((D.cechColumnAugmentation 0).f 0 ≫ D.deRhamTermProjection (.mk 0) 0 t) ≫ q = _
    rw [D.cechColumnAugmentation_zero_π]
    simp only [CompactSNCBoundary.cechComponentPart,Category.assoc]
    exact congrArg (fun f => (D.cechConstantsIso 0).hom ≫
      Pi.π (fun v : D.Tuple (.mk 0) => constantsColumn (D.tupleAmbient v)) t ≫ f)
      (columnAugmentation_zero_π (D.tupleAmbient t) i)
  have hleft : (a ≫ b) ≫ p ≫ q = locallyConstantDirectImage (componentPointsMap (D.tupleAmbient t) i) ≫ j := by
    calc
      _ = (a ≫ (b ≫ p)) ≫ q :=
        (Category.assoc (a ≫ b) p q).symm.trans (congrArg (· ≫ q) (Category.assoc a b p))
      _ = (a ≫ (ambientRestriction (D.tupleAmbient t)).f 0) ≫ q :=
        congrArg (fun v => (a ≫ v) ≫ q) h
      _ = _ := (Category.assoc _ _ _).trans (ambientRestriction_constant (D.tupleAmbient t) i)
  have hright : ((r ≫ s ≫ g) ≫ p) ≫ q =
      locallyConstantDirectImage (componentPointsMap (D.tupleAmbient t) i) ≫ j := by
    calc
      _ = r ≫ s ≫ ((g ≫ p) ≫ q) := by simp only [Category.assoc]
      _ = r ≫ s ≫ D.cechComponentPart 0 t i ≫ j := congrArg (fun f => r ≫ s ≫ f) hg
      _ = _ :=
        (Category.assoc r s (D.cechComponentPart 0 t i ≫ j)).symm.trans
          ((Category.assoc (r ≫ s) (D.cechComponentPart 0 t i) j).symm.trans
            (congrArg (· ≫ j) ((Category.assoc r s (D.cechComponentPart 0 t i)).trans
              (D.restrictConstant_component t i))))
  exact hleft.trans hright.symm

#print axioms CompactSNCBoundary.ambientDeRhamRestriction
#print axioms CompactSNCBoundary.ambientDeRhamRestriction_form
#print axioms CompactSNCBoundary.ambientToZero_constant

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
