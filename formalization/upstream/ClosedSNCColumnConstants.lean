import MumfordUpstream.ClosedSNCDeRhamColumns
import MumfordUpstream.ClosedProjectiveConstants
import MumfordUpstream.ClosedConstantHomeomorph
import MumfordUpstream.ClosedCechProduct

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
open MumfordUpstream.ProjectiveClosedRotationCodifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev PT (W : Variety) := schemeComplexPointsFunctor.obj W.toOver
private abbrev single (X : TopCat.{0}) := CochainComplex.single₀ (FormSheaves X)

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

abbrev CompactSNCBoundary.closedComponent (i : Fin D.count) : Set (PT W) :=
  range (schemeComplexPoints.map (D.inclusion i))

theorem CompactSNCBoundary.closedComponent_isClosed (i : Fin D.count) : IsClosed (D.closedComponent i) := by
  let : IsClosedImmersion (D.inclusion i).left := D.closedInclusion i
  exact (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion (D.inclusion i)).isClosed_range

private theorem tupleAnalyticIntersection {n : SimplexCategory} (t : D.Tuple n) :
    D.analyticIntersection (D.tupleSupport t) = intersection D.closedComponent t := by
  ext x
  simp only [CompactSNCBoundary.analyticIntersection,intersection,mem_iInter]
  constructor
  · intro h k
    exact h ⟨t k, Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  · intro h i
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp i.property
    exact hk ▸ h k

def CompactSNCBoundary.tupleClosedHomeomorph {n : SimplexCategory} (t : D.Tuple n) :
    schemeComplexPoints (D.tupleStratum t).toOver ≃ₜ intersection D.closedComponent t :=
  (D.intersectionPointsHomeomorph (D.tupleSupport t) (D.tupleSupport_nonempty t)).trans
    (Homeomorph.setCongr (tupleAnalyticIntersection D t))

@[simp]
theorem CompactSNCBoundary.tupleClosedHomeomorph_val {n : SimplexCategory} (t : D.Tuple n)
    (x : schemeComplexPoints (D.tupleStratum t).toOver) :
    (D.tupleClosedHomeomorph t x).val = schemeComplexPoints.map (D.tupleAmbient t) x :=
  rfl

private def tupleConstantsIso {n : ℕ} (t : D.Tuple (.mk n)) :
    Mumford.ClosedCechProduct.factor D.closedComponent t ≅ constantsColumn (D.tupleAmbient t) :=
  (Mumford.ClosedConstantHomeomorph.directImageIso (schemeComplexPointsFunctor.map (D.tupleAmbient t))
    (Mumford.ClosedConstantExtension.inclusion (intersection D.closedComponent t))
    (D.tupleClosedHomeomorph t) (D.tupleClosedHomeomorph_val t)).symm ≪≫
      stratumConstantsIso (D.tupleAmbient t)

def CompactSNCBoundary.cechConstantsIso (n : ℕ) :
    rowSheaf D.closedComponent (n+1) ≅ ∏ᶜ (fun t : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient t)) :=
  Mumford.ClosedCechProduct.productIso D.closedComponent (n+1) ≪≫
    Pi.mapIso (tupleConstantsIso D (n := n))

def CompactSNCBoundary.cechColumnAugmentation (n : ℕ) :
    (single (PT W)).obj (rowSheaf D.closedComponent (n+1)) ⟶ D.deRhamTerm (.mk n) :=
  (single (PT W)).map (D.cechConstantsIso n).hom ≫
    piComparison (single (PT W)) (fun t : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient t)) ≫
      Limits.Pi.map (fun t : D.Tuple (.mk n) => columnAugmentation (D.tupleAmbient t))

def CompactSNCBoundary.cechComponentPart (n : ℕ) (t : D.Tuple (.mk n))
    (i : irreducibleComponents (D.tupleStratum t).carrier) :
    rowSheaf D.closedComponent (n+1) ⟶ componentConstants (D.tupleAmbient t) i :=
  (D.cechConstantsIso n).hom ≫ Pi.π (fun t : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient t)) t ≫
    Pi.π (componentConstants (D.tupleAmbient t)) i

private theorem rowProductIso_hom_π (n : ℕ) (t : D.Tuple (.mk n)) :
    (Mumford.ClosedCechProduct.productIso D.closedComponent (n+1)).hom ≫
      Pi.π (Mumford.ClosedCechProduct.factor D.closedComponent (n := n+1)) t =
    Mumford.ClosedCechProduct.projection D.closedComponent t :=
  (limit.isLimit _).fac (Mumford.ClosedCechProduct.fan D.closedComponent (n+1)) ⟨t⟩

private theorem cechConstantsIso_hom_π (n : ℕ) (t : D.Tuple (.mk n)) :
    (D.cechConstantsIso n).hom ≫ Pi.π (fun t : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient t)) t =
      Mumford.ClosedCechProduct.projection D.closedComponent t ≫ (tupleConstantsIso D t).hom := by
  change ((Mumford.ClosedCechProduct.productIso D.closedComponent (n+1)).hom ≫
      Limits.Pi.map (fun t => (tupleConstantsIso D (n := n) t).hom)) ≫
      Pi.π (fun t : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient t)) t = _
  rw [Category.assoc,Pi.map_π,← Category.assoc,rowProductIso_hom_π]

private theorem cechColumnAugmentation_π (n : ℕ) (t : D.Tuple (.mk n)) :
    D.cechColumnAugmentation n ≫ Pi.π (fun s : D.Tuple (.mk n) => column (D.tupleAmbient s)) t =
      (single (PT W)).map
        ((D.cechConstantsIso n).hom ≫ Pi.π (fun s : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient s)) t) ≫
        columnAugmentation (D.tupleAmbient t) := by
  simp only [CompactSNCBoundary.cechColumnAugmentation,Functor.map_comp, Category.assoc,
    Pi.map_π,piComparison_comp_π_assoc]

theorem CompactSNCBoundary.cechColumnAugmentation_zero_π (n : ℕ) (t : D.Tuple (.mk n)) :
    (D.cechColumnAugmentation n).f 0 ≫ D.deRhamTermProjection (.mk n) 0 t =
      (D.cechConstantsIso n).hom ≫ Pi.π (fun s : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient s)) t ≫
        (columnAugmentation (D.tupleAmbient t)).f 0 := by
  have h := congrArg
    (fun a : (single (PT W)).obj (rowSheaf D.closedComponent (n+1)) ⟶ column (D.tupleAmbient t) => a.f 0)
    (cechColumnAugmentation_π D n t)
  change (D.cechColumnAugmentation n).f 0 ≫ D.deRhamTermProjection (.mk n) 0 t =
    ((D.cechConstantsIso n).hom ≫ Pi.π (fun s : D.Tuple (.mk n) => constantsColumn (D.tupleAmbient s)) t) ≫
      (columnAugmentation (D.tupleAmbient t)).f 0 at h
  exact h.trans (Category.assoc _ _ _)

def CompactSNCBoundary.closedComponentSectionPoint (n : ℕ) (t : D.Tuple (.mk n))
    (i : irreducibleComponents (D.tupleStratum t).carrier) (O : Opens (PT W)) :
    C(componentOpen (D.tupleAmbient t) i O,↥((O : Set (PT W)) ∩ intersection D.closedComponent t)) := by
  have hx (x : componentOpen (D.tupleAmbient t) i O) :
      componentPointsMap (D.tupleAmbient t) i x.val ∈ intersection D.closedComponent t := by
    let y := (D.tupleClosedHomeomorph t
      (schemeComplexPoints.map (Image.inclusion (D.tupleStratum t) i) x.val))
    change schemeComplexPoints.map (Image.inclusion (D.tupleStratum t) i ≫ D.tupleAmbient t) x.val ∈ _
    rw [schemeComplexPoints.map_comp]
    exact y.property
  exact ⟨fun x => ⟨componentPointsMap (D.tupleAmbient t) i x.val,x.property,hx x⟩,
    ((componentPointsMap (D.tupleAmbient t) i).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem CompactSNCBoundary.closedComponentSectionPoint_val (n : ℕ) (t : D.Tuple (.mk n))
    (i : irreducibleComponents (D.tupleStratum t).carrier) (O : Opens (PT W))
    (x : componentOpen (D.tupleAmbient t) i O) :
    (D.closedComponentSectionPoint n t i O x).val =
      componentPointsMap (D.tupleAmbient t) i x.val :=
  rfl

theorem CompactSNCBoundary.cechComponentPart_apply (n : ℕ) (t : D.Tuple (.mk n))
    (i : irreducibleComponents (D.tupleStratum t).carrier) (O : Opens (PT W))
    (a : Sections D.closedComponent O (n+1)) :
    ((D.cechComponentPart n t i).hom.app (op O)).hom a =
      (a t).comap (D.closedComponentSectionPoint n t i O) := by
  unfold CompactSNCBoundary.cechComponentPart
  rw [← Category.assoc,cechConstantsIso_hom_π,Category.assoc]
  change (((Mumford.ClosedCechProduct.projection D.closedComponent t ≫
      (tupleConstantsIso D t).hom ≫ Pi.π (componentConstants (D.tupleAmbient t)) i).hom.app (op O))).hom a = _
  unfold tupleConstantsIso
  simp only [Iso.trans_hom, Iso.symm_hom,Category.assoc,stratumConstantsIso_hom_π]
  apply LocallyConstant.ext
  intro x
  rfl

#print axioms CompactSNCBoundary.cechComponentPart_apply

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
