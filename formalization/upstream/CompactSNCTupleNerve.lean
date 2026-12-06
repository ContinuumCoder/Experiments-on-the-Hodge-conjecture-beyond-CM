import MumfordUpstream.CompactSNCProjectiveIntersections
import MumfordUpstream.FiniteSmoothProjectiveCoproduct
import MumfordUpstream.AugmentedProjectiveSimplicialRestriction

/-! The ordered Čech nerve of the closed boundary components, with its
actual augmentation to the smooth projective ambient scheme. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open Mumford.Betti
open MumfordUpstream.ProjectiveClosedRotationCodifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

abbrev CompactSNCBoundary.Tuple (n : SimplexCategory) := Fin (n.len+1) → Fin D.count

def CompactSNCBoundary.tupleSupport {n : SimplexCategory} (t : D.Tuple n) : Finset (Fin D.count) :=
  Finset.univ.image t

theorem CompactSNCBoundary.tupleSupport_nonempty {n : SimplexCategory} (t : D.Tuple n) :
    (D.tupleSupport t).Nonempty :=
  ⟨t 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

theorem CompactSNCBoundary.tupleSupport_precomp {m n : SimplexCategory} (f : m ⟶ n) (t : D.Tuple n) :
    D.tupleSupport (t ∘ f.toOrderHom) ⊆ D.tupleSupport t := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨f.toOrderHom b, Finset.mem_univ _, rfl⟩

abbrev CompactSNCBoundary.tupleStratum {n : SimplexCategory} (t : D.Tuple n) :=
  D.intersectionPresentation (D.tupleSupport t) (D.tupleSupport_nonempty t)

abbrev CompactSNCBoundary.tupleAmbient {n : SimplexCategory} (t : D.Tuple n) : (D.tupleStratum t).toOver ⟶ W.toOver :=
  D.intersectionToAmbient (D.tupleSupport t) (D.tupleSupport_nonempty t)

private instance tupleAmbient_mono {n : SimplexCategory} (t : D.Tuple n) : Mono (D.tupleAmbient t) := by
  let : Mono ((Over.forget _).map (D.tupleAmbient t)) :=
    inferInstanceAs (Mono (D.intersectionIdeal (D.tupleSupport t)).subschemeι)
  exact (Over.forget _).mono_of_mono_map (f := D.tupleAmbient t) inferInstance

abbrev CompactSNCBoundary.tupleFace {m n : SimplexCategory} (f : m ⟶ n) (t : D.Tuple n) :
    (D.tupleStratum t).toOver ⟶ (D.tupleStratum (t ∘ f.toOrderHom)).toOver :=
  D.intersectionFace (D.tupleSupport_nonempty _) (D.tupleSupport_nonempty t) (D.tupleSupport_precomp f t)

@[reassoc, simp]
theorem CompactSNCBoundary.tupleFace_ambient {m n : SimplexCategory} (f : m ⟶ n) (t : D.Tuple n) :
    D.tupleFace f t ≫ D.tupleAmbient (t ∘ f.toOrderHom) = D.tupleAmbient t :=
  D.intersectionFace_toAmbient _ _ _

abbrev CompactSNCBoundary.tupleCoproduct (n : SimplexCategory) : SmoothProjectivePresentation :=
  FiniteSmoothProjectiveCoproduct.presentation (fun t : D.Tuple n => D.tupleStratum t)

abbrev CompactSNCBoundary.tupleIncl {n : SimplexCategory} (t : D.Tuple n) :
    (D.tupleStratum t).toOver ⟶ (D.tupleCoproduct n).toOver :=
  FiniteSmoothProjectiveCoproduct.inclusion _ t

def CompactSNCBoundary.tupleMap {m n : SimplexCategory} (f : m ⟶ n) :
    (D.tupleCoproduct n).toOver ⟶ (D.tupleCoproduct m).toOver :=
  FiniteSmoothProjectiveCoproduct.desc _ (fun t => D.tupleFace f t ≫ D.tupleIncl (t ∘ f.toOrderHom))

@[reassoc, simp]
theorem CompactSNCBoundary.tupleIncl_map {m n : SimplexCategory} (f : m ⟶ n) (t : D.Tuple n) :
    D.tupleIncl t ≫ D.tupleMap f = D.tupleFace f t ≫ D.tupleIncl (t ∘ f.toOrderHom) :=
  FiniteSmoothProjectiveCoproduct.inclusion_desc _ _ t

/-- The actual simplicial smooth projective scheme of the boundary. -/
def CompactSNCBoundary.tupleNerve : SimplicialObject SmoothProjectiveSchemeCat where
  obj n := D.tupleCoproduct n.unop
  map f := ⟨D.tupleMap f.unop⟩
  map_id n := by
    apply InducedCategory.hom_ext
    change D.tupleMap (𝟙 n.unop) = 𝟙 _
    apply FiniteSmoothProjectiveCoproduct.hom_ext
    intro t
    change D.tupleIncl t ≫ D.tupleMap (𝟙 n.unop) = D.tupleIncl t ≫ 𝟙 _
    rw [D.tupleIncl_map,Category.comp_id]
    have hFace : D.tupleFace (𝟙 n.unop) t = 𝟙 (D.tupleStratum t).toOver := by
      apply (cancel_mono (D.tupleAmbient t)).mp
      exact (D.tupleFace_ambient (𝟙 n.unop) t).trans (Category.id_comp _).symm
    rw [hFace,Category.id_comp]
    rfl
  map_comp f g := by
    apply InducedCategory.hom_ext
    change D.tupleMap (g.unop ≫ f.unop) = D.tupleMap f.unop ≫ D.tupleMap g.unop
    apply FiniteSmoothProjectiveCoproduct.hom_ext
    intro t
    change D.tupleIncl t ≫ D.tupleMap (g.unop ≫ f.unop) = D.tupleIncl t ≫ D.tupleMap f.unop ≫ D.tupleMap g.unop
    rw [D.tupleIncl_map, D.tupleIncl_map_assoc, D.tupleIncl_map, ← Category.assoc]
    have hFace : D.tupleFace (g.unop ≫ f.unop) t =
        D.tupleFace f.unop t ≫ D.tupleFace g.unop (t ∘ f.unop.toOrderHom) := by
      apply (cancel_mono (D.tupleAmbient (t ∘ (g.unop ≫ f.unop).toOrderHom))).mp
      calc
        _ = D.tupleAmbient t := D.tupleFace_ambient _ _
        _ = D.tupleFace f.unop t ≫ D.tupleAmbient (t ∘ f.unop.toOrderHom) :=
          (D.tupleFace_ambient _ _).symm
        _ = _ := by
          have he := D.tupleFace_ambient g.unop (t ∘ f.unop.toOrderHom)
          exact (congrArg (fun a => D.tupleFace f.unop t ≫ a) he.symm).trans
            (Category.assoc _ _ _).symm
    rw [hFace]
    rfl

def CompactSNCBoundary.tupleAugmentation :
    D.tupleNerve ⟶ (Functor.const _).obj (W.presentation : SmoothProjectiveSchemeCat) where
  app n := ⟨FiniteSmoothProjectiveCoproduct.desc _ (fun (t : D.Tuple n.unop) => D.tupleAmbient t)⟩
  naturality m n f := by
    apply InducedCategory.hom_ext
    change D.tupleMap f.unop ≫ FiniteSmoothProjectiveCoproduct.desc _ _ =
      FiniteSmoothProjectiveCoproduct.desc _ _ ≫ 𝟙 W.toOver
    rw [Category.comp_id]
    apply FiniteSmoothProjectiveCoproduct.hom_ext
    intro t
    rw [D.tupleIncl_map_assoc, FiniteSmoothProjectiveCoproduct.inclusion_desc,
      D.tupleFace_ambient, FiniteSmoothProjectiveCoproduct.inclusion_desc]

#print axioms CompactSNCBoundary.tupleNerve
#print axioms CompactSNCBoundary.tupleAugmentation

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
