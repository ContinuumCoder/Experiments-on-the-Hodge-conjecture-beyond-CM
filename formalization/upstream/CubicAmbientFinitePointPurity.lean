import MumfordUpstream.CubicAmbientSeparation
import MumfordUpstream.CubicRelativePurity
import OAI.AlgebraicGeometry.CycleClass.Geometric.NormalChartPurity

/-! Local purity at finite point supports in the compact ambient bundle. -/

namespace MumfordUpstream.CubicAmbientPointPurity

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Topology
open Mumford.Cubic
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev E := Fin 0 → ℂ

private def centerPointChart {F : Type} [NormedAddCommGroup F] (v : F) : F ≃ₜ E × F where
  toFun z := (0, z - v)
  invFun z := z.2 + v
  left_inv z := sub_add_cancel z v
  right_inv z := Prod.ext (Subsingleton.elim _ _) (add_sub_cancel_right z.2 v)
  continuous_toFun := continuous_const.prodMk (continuous_id.sub continuous_const)
  continuous_invFun := continuous_snd.add continuous_const

private theorem singletonNormalChart {F : Type} [NormedAddCommGroup F]
    (S : Set ambientTop) (hS : S.Finite) (a : S) (f : F → ambientTop) (hf : IsOpenEmbedding f)
    (z : F) (hz : f z = a.val) : Nonempty (ImmersionNormalPair E F (Subtype.val : S → ambientTop) a) := by
  let : T2Space ambientTop := compactAmbient_t2Space
  let g := hf.toOpenPartialHomeomorph f
  let e := g.symm.trans (centerPointChart z).toOpenPartialHomeomorph
  have hs : (a : ambientTop) ∈ e.source := by
    refine ⟨?_, Set.mem_univ _⟩
    exact hz ▸ g.map_source (by simp [g] : z ∈ g.source)
  have h₀ : e a.val = (0, 0) := by
    change centerPointChart z (g.symm a.val) = (0, 0)
    rw [← hz]
    change centerPointChart z (g.symm (g z)) = (0, 0)
    rw [g.left_inv (by simp [g])]
    exact Prod.ext rfl (sub_self _)
  let W := e.source ∩ (S \ {a.val})ᶜ
  have hW : IsOpen W := e.open_source.inter ((hS.subset sdiff_subset).isClosed.isOpen_compl)
  have hSub : W ⊆ e.source := inter_subset_left
  have hWa : a.val ∈ W := ⟨hs, by simp⟩
  have hO : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW hSub
  have hMem : (0, 0) ∈ e '' W := ⟨a.val, hWa, h₀⟩
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hO (0, 0) hMem
  have hProduct : Metric.ball (0 : E) r ×ˢ Metric.ball (0 : F) r ⊆ e '' W := by
    simpa only [ball_prod_same] using hBall
  have hTarget : e '' W ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact e.map_source (hSub hq)
  refine ⟨⟨r, hr, e, hProduct.trans hTarget, hs, h₀, ?_⟩⟩
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hProduct hw
  rw [e.left_inv (hSub hq)]
  have hq₁ : q ∉ S \ {a.val} := hq.2
  constructor
  · rintro ⟨u, hu⟩
    have hqa : q = a.val := by
      by_contra hne
      exact hq₁ ⟨hu ▸ u.property, by simpa using hne⟩
    rw [hqa, h₀]
  · intro hq₂
    have hEq : e q = e a.val := (Prod.ext (Subsingleton.elim _ _) hq₂).trans h₀.symm
    have hqa : q = a.val := e.injOn (hSub hq) hs hEq
    exact ⟨a, hqa.symm⟩

private theorem finiteSetNormalChart (S : Set ambientTop) (hS : S.Finite) (a : S) :
    ∃ p : Fin 5, Nonempty (ImmersionNormalPair E (ProjectivePatchIndex p → ℂ)
      (Subtype.val : S → ambientTop) a) := by
  have hChart (infty : Bool) (v : Ambient) (hv : chartInclusion infty v = a.val) :
      ∃ p : Fin 5, Nonempty (ImmersionNormalPair E (ProjectivePatchIndex p → ℂ)
        (Subtype.val : S → ambientTop) a) := by
    obtain ⟨p, z, hz⟩ := projectivePatchMap_lift infty v
    exact ⟨p, singletonNormalChart S hS a (projectivePatchMap infty p)
      (projectivePatchMap_isOpenEmbedding infty p) z (hz.trans hv)⟩
  obtain ⟨v, hv⟩ := Quotient.exists_rep a.val
  rcases v with v | v
  · exact hChart false v hv
  · exact hChart true v hv

/-- At any point of a finite closed support, the local relative group has the
real normal degree ten of the ambient fivefold. -/
theorem compactAmbientRelativeFiniteSupportStalk_isZero (S : Set ambientTop) (hS : S.Finite) (a : S)
    (n : ℕ) (hn : n ≠ 10) : IsZero
    (TopCat.Presheaf.stalk (relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) ambientTop Sᶜ n) a.val) := by
  obtain ⟨p, ⟨P⟩⟩ := finiteSetNormalChart S hS a
  have hFin : Module.finrank ℂ (ProjectivePatchIndex p → ℂ) = 5 := by
    simp [ProjectivePatchIndex, Fintype.card_subtype_compl]
  have hRange : Set.range (Subtype.val : S → ambientTop) = S := Subtype.range_val
  exact Eq.mp (congrArg (fun R : Set ambientTop => IsZero
    (TopCat.Presheaf.stalk (relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) ambientTop Rᶜ n) a.val)) hRange)
    (P.relativeCohomologyStalk_isZero n (by simpa [hFin] using hn))

theorem finiteSupportClosed (S : Set ambientTop) (hS : S.Finite) : IsClosed S := by
  let : T2Space ambientTop := compactAmbient_t2Space
  exact hS.isClosed

/-- The regular ambient open obtained by removing a finite closed set. -/
def finiteSupportComplement (S : Set ambientTop) (hS : S.Finite) : Opens ambientTop :=
  ⟨Sᶜ, (finiteSupportClosed S hS).isOpen_compl⟩

end
end MumfordUpstream.CubicAmbientPointPurity
