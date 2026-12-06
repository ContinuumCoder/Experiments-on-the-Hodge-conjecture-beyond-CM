import MumfordUpstream.ClosedProjectiveDeRhamColumn
import MumfordUpstream.CompactSNCTupleNerve
import MumfordUpstream.ProjectiveSimplicialRestriction
import Mathlib.CategoryTheory.Linear.Yoneda

/-! The closed de Rham columns of the actual tuple intersections,
with their genuine simplicial restriction maps. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits Opposite TopologicalSpace Topology
open Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open _root_.AlgebraicTopology.AlternatingCofaceMapComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev PT (W : Variety) := schemeComplexPointsFunctor.obj W.toOver

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

private instance tupleAmbient_mono' {n : SimplexCategory} (t : D.Tuple n) : Mono (D.tupleAmbient t) := by
  let : Mono ((Over.forget _).map (D.tupleAmbient t)) :=
    inferInstanceAs (Mono (D.intersectionIdeal (D.tupleSupport t)).subschemeι)
  exact (Over.forget _).mono_of_mono_map (f := D.tupleAmbient t) inferInstance

abbrev CompactSNCBoundary.deRhamTerm (n : SimplexCategory) : SheafCochains (PT W) :=
  ∏ᶜ fun t : D.Tuple n => column (D.tupleAmbient t)

private def tupleRestriction {m n : SimplexCategory} (f : m ⟶ n) (t : D.Tuple n) :
    column (D.tupleAmbient (t ∘ f.toOrderHom)) ⟶ column (D.tupleAmbient t) :=
  columnPullback (D.tupleFace f t) (D.tupleAmbient t) (D.tupleAmbient (t ∘ f.toOrderHom))
    (D.tupleFace_ambient f t)

private theorem pullback_congr {P Q : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (f g : P.toOver ⟶ Q.toOver) (hf : f ≫ q = p) (hg : g ≫ q = p) (h : f = g) :
    columnPullback f p q hf = columnPullback g p q hg := by
  subst g
  rfl

def CompactSNCBoundary.deRhamCoface {m n : SimplexCategory} (f : m ⟶ n) :
    D.deRhamTerm m ⟶ D.deRhamTerm n :=
  Pi.lift fun t => Pi.π (fun s : D.Tuple m => column (D.tupleAmbient s)) (t ∘ f.toOrderHom) ≫
    tupleRestriction D f t

@[reassoc, simp]
theorem CompactSNCBoundary.deRhamCoface_π {m n : SimplexCategory} (f : m ⟶ n) (t : D.Tuple n) :
    D.deRhamCoface f ≫ Pi.π (fun s : D.Tuple n => column (D.tupleAmbient s)) t =
      Pi.π (fun s : D.Tuple m => column (D.tupleAmbient s)) (t ∘ f.toOrderHom) ≫ tupleRestriction D f t :=
  Pi.lift_comp_π _ _

private theorem tupleFace_id {n : SimplexCategory} (t : D.Tuple n) :
    D.tupleFace (𝟙 n) t = 𝟙 (D.tupleStratum t).toOver := by
  apply (cancel_mono (D.tupleAmbient t)).mp
  exact (D.tupleFace_ambient (𝟙 n) t).trans (Category.id_comp _).symm

private theorem tupleFace_comp {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) (t : D.Tuple n) :
    D.tupleFace (f ≫ g) t = D.tupleFace g t ≫ D.tupleFace f (t ∘ g.toOrderHom) := by
  apply (cancel_mono (D.tupleAmbient (t ∘ (f ≫ g).toOrderHom))).mp
  calc
    _ = D.tupleAmbient t := D.tupleFace_ambient _ _
    _ = D.tupleFace g t ≫ D.tupleAmbient (t ∘ g.toOrderHom) :=
      (D.tupleFace_ambient _ _).symm
    _ = _ := by
      rw [Category.assoc, show D.tupleFace f (t ∘ g.toOrderHom) ≫ D.tupleAmbient (t ∘ (f ≫ g).toOrderHom) =
        D.tupleAmbient (t ∘ g.toOrderHom) from D.tupleFace_ambient _ _]

/-- The de Rham columns form the cosimplicial complex over the ambient analytic space. -/
def CompactSNCBoundary.deRhamColumns : CosimplicialObject (SheafCochains (PT W)) where
  obj := D.deRhamTerm
  map := D.deRhamCoface
  map_id n := by
    apply Pi.hom_ext
    intro t
    rw [D.deRhamCoface_π,Category.id_comp]
    change Pi.π (fun s : D.Tuple n => column (D.tupleAmbient s)) t ≫
      tupleRestriction D (𝟙 n) t = Pi.π (fun s : D.Tuple n => column (D.tupleAmbient s)) t
    have hi : tupleRestriction D (𝟙 n) t = 𝟙 (column (D.tupleAmbient t)) := by
      unfold tupleRestriction
      exact (pullback_congr _ _ _ _ _ _ (tupleFace_id D t)).trans (columnPullback_id _)
    rw [hi,Category.comp_id]
  map_comp f g := by
    apply Pi.hom_ext
    intro t
    rw [D.deRhamCoface_π,Category.assoc,D.deRhamCoface_π,← Category.assoc,
      D.deRhamCoface_π,Category.assoc]
    have hh : tupleRestriction D (f ≫ g) t =
        tupleRestriction D f (t ∘ g.toOrderHom) ≫ tupleRestriction D g t := by
      unfold tupleRestriction
      have hcomp : (D.tupleFace g t ≫ D.tupleFace f (t ∘ g.toOrderHom)) ≫
          D.tupleAmbient (t ∘ (f ≫ g).toOrderHom) = D.tupleAmbient t := by
        rw [← tupleFace_comp]
        exact D.tupleFace_ambient _ _
      refine (pullback_congr _ _ _ _ _ hcomp (tupleFace_comp D f g t)).trans ?_
      exact (columnPullback_comp _ _ _ _ _ _ _).symm
    rw [hh]
    rfl

abbrev CompactSNCBoundary.deRhamBicomplex :
    HomologicalComplex₂ (FormSheaves (PT W)) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (_root_.AlgebraicTopology.alternatingCofaceMapComplex (SheafCochains (PT W))).obj D.deRhamColumns

private abbrev evalSheaves (W : Variety) (q : ℕ) :=
  HomologicalComplex.eval (FormSheaves (PT W)) (ComplexShape.up ℕ) q

abbrev CompactSNCBoundary.deRhamTermProjection (n : SimplexCategory) (q : ℕ) (t : D.Tuple n) :
    (D.deRhamTerm n).X q ⟶ (column (D.tupleAmbient t)).X q :=
  (Pi.π (fun s : D.Tuple n => column (D.tupleAmbient s)) t).f q

def CompactSNCBoundary.deRhamTermLift (n : SimplexCategory) (q : ℕ) {A : FormSheaves (PT W)}
    (g : ∀ t : D.Tuple n, A ⟶ (column (D.tupleAmbient t)).X q) :
    A ⟶ (D.deRhamTerm n).X q :=
  Pi.lift g ≫ inv (piComparison (evalSheaves W q) (fun t : D.Tuple n => column (D.tupleAmbient t)))

@[simp, reassoc]
theorem CompactSNCBoundary.deRhamTermLift_projection (n : SimplexCategory) (q : ℕ) {A : FormSheaves (PT W)}
    (g : ∀ t : D.Tuple n, A ⟶ (column (D.tupleAmbient t)).X q) (t : D.Tuple n) :
    D.deRhamTermLift n q g ≫ D.deRhamTermProjection n q t = g t := by
  change (Pi.lift g ≫ inv (piComparison (evalSheaves W q) _)) ≫
    (evalSheaves W q).map (Pi.π (fun s : D.Tuple n => column (D.tupleAmbient s)) t) = _
  rw [Category.assoc, ← piComparison_comp_π, IsIso.inv_hom_id_assoc]
  exact Pi.lift_comp_π g t

theorem CompactSNCBoundary.deRhamTerm_hom_ext (n : SimplexCategory) (q : ℕ)
    {A : FormSheaves (PT W)} (g h : A ⟶ (D.deRhamTerm n).X q)
    (he : ∀ t, g ≫ D.deRhamTermProjection n q t = h ≫ D.deRhamTermProjection n q t) : g = h := by
  apply (cancel_mono (piComparison (evalSheaves W q) (fun t : D.Tuple n => column (D.tupleAmbient t)))).mp
  apply Pi.hom_ext
  intro t
  rw [Category.assoc,Category.assoc,piComparison_comp_π]
  exact he t

abbrev CompactSNCBoundary.globalSections (_D : CompactSNCBoundary W j) :
    FormSheaves (PT W) ⥤ ModuleCat ℂ :=
  (linearCoyoneda ℂ (FormSheaves (PT W))).obj (op (standardConstantSheaf (PT W)))

private def tupleFormLinear (n : SimplexCategory) (q : ℕ) (t : D.Tuple n) :
    (D.tupleCoproduct n).componentForms q →ₗ[ℂ]
      (standardConstantSheaf (PT W) ⟶ (column (D.tupleAmbient t)).X q) :=
  (columnFormLinear (D.tupleAmbient t) q).comp (componentSmoothPullback (D.tupleIncl t) q)

def CompactSNCBoundary.deRhamFormLinear (n : SimplexCategory) (q : ℕ) :
    (D.tupleCoproduct n).componentForms q →ₗ[ℂ] (standardConstantSheaf (PT W) ⟶ (D.deRhamTerm n).X q) where
  toFun a := D.deRhamTermLift n q (fun t => tupleFormLinear D n q t a)
  map_add' a b := by
    apply D.deRhamTerm_hom_ext
    intro t
    simp only [D.deRhamTermLift_projection,Preadditive.add_comp,map_add]
  map_smul' c a := by
    apply D.deRhamTerm_hom_ext
    intro t
    simp only [D.deRhamTermLift_projection,RingHom.id_apply,Linear.smul_comp,map_smul]

@[reassoc, simp]
theorem CompactSNCBoundary.deRhamFormLinear_projection (n : SimplexCategory) (q : ℕ)
    (a : (D.tupleCoproduct n).componentForms q) (t : D.Tuple n) :
    D.deRhamFormLinear n q a ≫ D.deRhamTermProjection n q t =
      columnFormHom (D.tupleAmbient t) q (componentSmoothPullback (D.tupleIncl t) q a) :=
  D.deRhamTermLift_projection n q _ t

theorem CompactSNCBoundary.deRhamFormLinear_d (n : SimplexCategory) (q : ℕ)
    (a : (D.tupleCoproduct n).componentForms q) :
    D.deRhamFormLinear n q a ≫ (D.deRhamTerm n).d q (q+1) =
      D.deRhamFormLinear n (q+1) ((D.tupleCoproduct n).componentExteriorDerivative q a) := by
  apply D.deRhamTerm_hom_ext
  intro t
  let i := Pi.π (fun s : D.Tuple n => column (D.tupleAmbient s)) t
  have hi : (D.deRhamTerm n).d q (q+1) ≫ D.deRhamTermProjection n (q+1) t =
      D.deRhamTermProjection n q t ≫ (column (D.tupleAmbient t)).d q (q+1) :=
    (i.comm q (q+1)).symm
  rw [Category.assoc,hi,← Category.assoc,D.deRhamFormLinear_projection,
    columnFormHom_d,D.deRhamFormLinear_projection,componentSmoothPullback_d]

theorem CompactSNCBoundary.deRhamFormLinear_natural {m n : SimplexCategory} (f : m ⟶ n) (q : ℕ)
    (a : (D.tupleCoproduct m).componentForms q) :
    D.deRhamFormLinear m q a ≫ (D.deRhamCoface f).f q =
      D.deRhamFormLinear n q (componentSmoothPullback (D.tupleMap f) q a) := by
  apply D.deRhamTerm_hom_ext
  intro t
  let s := t ∘ f.toOrderHom
  have hp : (D.deRhamCoface f).f q ≫ D.deRhamTermProjection n q t =
      D.deRhamTermProjection m q s ≫ (tupleRestriction D f t).f q :=
    congrArg (fun z : D.deRhamTerm m ⟶ column (D.tupleAmbient t) => z.f q) (D.deRhamCoface_π f t)
  rw [Category.assoc,hp,← Category.assoc,D.deRhamFormLinear_projection,
    D.deRhamFormLinear_projection]
  unfold tupleRestriction
  rw [columnFormHom_pullback, ← componentSmoothPullback_comp,← componentSmoothPullback_comp,
    D.tupleIncl_map]

def CompactSNCBoundary.deRhamColumnComparison (n : SimplexCategory) :
    (D.tupleCoproduct n).componentDeRhamComplex ⟶
      ((D.globalSections).mapHomologicalComplex (ComplexShape.up ℕ)).obj (D.deRhamTerm n) where
  f q := ModuleCat.ofHom (D.deRhamFormLinear n q)
  comm' q r hr := by
    change q+1 = r at hr
    subst r
    rw [Functor.mapHomologicalComplex_obj_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,ModuleCat.hom_ofHom]
    rw [(D.tupleCoproduct n).componentDeRhamComplex_d_apply]
    change D.deRhamFormLinear n q a ≫ (D.deRhamTerm n).d q (q+1) =
      D.deRhamFormLinear n (q+1) ((D.tupleCoproduct n).componentExteriorDerivative q a)
    exact D.deRhamFormLinear_d n q a

#print axioms CompactSNCBoundary.deRhamColumns
#print axioms CompactSNCBoundary.deRhamFormLinear
#print axioms CompactSNCBoundary.deRhamColumnComparison

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
