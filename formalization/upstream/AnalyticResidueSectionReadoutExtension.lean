import MumfordUpstream.AnalyticResidueDiffeomorphReadoutExtension
import MumfordUpstream.AnalyticClosedChartResidueSections

/-! Extend the normal residue calculation from affine algebraic
generators to actual analytic sections on the closed chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.AffineNativeForms
open MumfordUpstream.NativeHolomorphicExteriorPullback MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineComplexScheme A).left] [Smooth (affineComplexScheme A).hom]
  (g : A) (hg : IsRegular g) {ι : Type} [Fintype ι] [LinearOrder ι]
  (b : Basis ι A Ω[A⁄ℂ]) (j : ι) (hd : KaehlerDifferential.D ℂ A g = b j)
  {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom] (f : X ⟶ affineComplexScheme A)
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  [FiniteDimensional ℝ N] [FiniteDimensional ℂ N]

private abbrev Z := affineComplexScheme A
private abbrev T := schemeComplexPoints (Z A)
private abbrev H := StructureMorphism.analyticHolomorphicStructureSheaf (Z A)
private abbrev L (q : ℕ) := affineCartierLogModule A (q+1) g hg
private abbrev M (q : ℕ) := (StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)).obj (L A g hg q)
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
local instance sectionResidueAffineIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (Z A).left)
local instance sectionResidueAffineSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (Z A).hom)
private abbrev num (q : ℕ) := affineAnalyticCartierNumerator A g (q+1) hg

variable (q : ℕ)
  (ρ : ∀ V : Opens (T A), (M A g hg q).val.obj (op V) →+ DeRhamComplex.forms (E X) (preimageOpen f V) q)
  (S : Opens (T A)) (T₀ : Opens (N × ℂ))
  (e : Diffeomorph 𝓘(ℂ,E (Z A)) 𝓘(ℂ,N × ℂ) S T₀ ∞)
  (d : Diffeomorph 𝓘(ℂ,E X) 𝓘(ℂ,N) (preimageOpen f S) (normalZeroOpen T₀) ∞)
  (y : preimageOpen f S) (v : Fin q → N)

private abbrev x : S := ⟨schemeComplexPoints.map f y.val,y.property⟩

def analyticResidueSectionTargetPoint (V : Opens (T A)) (hV : (x A f S y).val ∈ V) :
    (M A g hg q).val.obj (op V) →+ ℂ :=
  (holomorphicOpenDiffeomorphPointReadout d (preimageOpen f V) q y hV v).comp (ρ V)

include hd in
theorem analyticResidueSectionPoint_eq_of_units
    (hR : ∀ {V W : Opens (T A)} (k : V ⟶ W) (a : (M A g hg q).val.obj (op W)),
      let Ω := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
      let k' : preimageOpen f V ⟶ preimageOpen f W := (Opens.map (schemeComplexPointsFunctor.map f)).map k
      ρ V ((M A g hg q).val.map k.op a) = Ω.val.map k'.op (ρ W a))
    (hC : ∀ (V : Opens (T A)) (c : (H A).obj.obj (op V)) (a : (M A g hg q).val.obj (op V)),
      ∃ c' : C^∞⟮𝓘(ℂ,E X), preimageOpen f V; 𝓘(ℂ), ℂ⟯,
        ρ V (c • a) = c' • ρ V a ∧ ∀ z : preimageOpen f V, c' z =
          (show C^∞⟮𝓘(ℂ,E (Z A)), V; 𝓘(ℂ), ℂ⟯ from c) ⟨schemeComplexPoints.map f z.val,z.property⟩)
    (hUnit : ∀ (V : Opens (T A)), V ≤ S → ∀ (hV : (x A f S y).val ∈ V) (w : (L A g hg q).val.obj (op ⊤)),
      analyticResidueNumeratorPoint A g hg f q S T₀ e y v V hV (analyticUnitSectionOn (Z A) V w) =
        analyticResidueSectionTargetPoint A g hg f q ρ S T₀ d y v V hV (analyticUnitSectionOn (Z A) V w))
    (a : (M A g hg q).val.obj (op S)) :
    analyticResidueNumeratorPoint A g hg f q S T₀ e y v S (x A f S y).property a =
      analyticResidueSectionTargetPoint A g hg f q ρ S T₀ d y v S (x A f S y).property a := by
  let x₀ := x A f S y
  let ev (V : Opens (T A)) (hV : x₀.val ∈ V) (c : (H A).obj.obj (op V)) :=
    (show C^∞⟮𝓘(ℂ,E (Z A)), V; 𝓘(ℂ), ℂ⟯ from c) ⟨x₀.val,hV⟩
  let p (V : Opens (T A)) (_ : V ≤ S) (hV : x₀.val ∈ V) :=
    analyticResidueNumeratorPoint A g hg f q S T₀ e y v V hV
  let r (V : Opens (T A)) (_ : V ≤ S) (hV : x₀.val ∈ V) :=
    analyticResidueSectionTargetPoint A g hg f q ρ S T₀ d y v V hV
  let N₀ := num A g hg q
  let M₀ := M A g hg q
  apply analyticPrincipalLogSectionEvaluation_eq_of_units A q g hg b j hd x₀.val S ev p r
  · intro V W k hW hV a
    let ar := holomorphicOpenDiffeomorphPointReadout e V (q+1) x₀ hV
      (Fin.cons ((0,1) : N × ℂ) (fun k => (v k,0)))
    have h := PresheafOfModules.naturality_apply N₀.val k.op a
    change ar (N₀.val.app (op V) (M₀.val.map k.op a)) = _
    exact (congrArg ar h).trans (holomorphicOpenDiffeomorphPointReadout_restrict e k.le (q+1)
      x₀ hV _ (N₀.val.app (op W) a))
  · intro V W k hW hV a
    let rr := holomorphicOpenDiffeomorphPointReadout d (preimageOpen f V) q y hV v
    let k₀ := (Opens.map (schemeComplexPointsFunctor.map f)).map k
    change rr (ρ V (M₀.val.map k.op a)) = _
    exact (congrArg rr (hR k a)).trans (holomorphicOpenDiffeomorphPointReadout_restrict d k₀.le q y hV v (ρ W a))
  · intro V _ hV c a
    let ar := holomorphicOpenDiffeomorphPointReadout e V (q+1) x₀ hV
      (Fin.cons ((0,1) : N × ℂ) (fun k => (v k,0)))
    change ar (N₀.val.app (op V) (c • a)) = ev V hV c * ar (N₀.val.app (op V) a)
    exact (congrArg ar ((N₀.val.app (op V)).hom.map_smul c a)).trans
      (holomorphicOpenDiffeomorphPointReadout_smul e V (q+1) x₀ hV _ c (N₀.val.app (op V) a))
  · intro V _ hV c a
    let rr := holomorphicOpenDiffeomorphPointReadout d (preimageOpen f V) q y hV v
    obtain ⟨c',ha,hc⟩ := hC V c a
    change rr (ρ V (c • a)) = ev V hV c * rr (ρ V a)
    exact (congrArg rr ha).trans ((holomorphicOpenDiffeomorphPointReadout_smul d (preimageOpen f V)
      q y hV v c' (ρ V a)).trans (congrArg (· * rr (ρ V a)) (hc ⟨y.val,hV⟩)))
  · exact hUnit

#print axioms analyticResidueSectionPoint_eq_of_units

theorem analyticResidueSectionReadout_normal
    (he : ∀ z : preimageOpen f S, (e (x A f S z)).val = ((d z).val,0))
    (a : (M A g hg q).val.obj (op S))
    (hh : ∀ (y₀ : preimageOpen f S) (v₀ : Fin q → N),
      analyticResidueNumeratorPoint A g hg f q S T₀ e y₀ v₀ S (x A f S y₀).property a =
      analyticResidueSectionTargetPoint A g hg f q ρ S T₀ d y₀ v₀ S (x A f S y₀).property a) :
    HolomorphicPullback.pullback d.symm d.symm.contMDiff q (ρ S a) =
      nativeHolomorphicNormalResidue T₀ q
        (HolomorphicPullback.pullback e.symm e.symm.contMDiff (q+1) ((num A g hg q).val.app (op S) a)) := by
  let w := HolomorphicPullback.pullback e.symm e.symm.contMDiff (q+1) ((num A g hg q).val.app (op S) a)
  let r := HolomorphicPullback.pullback d.symm d.symm.contMDiff q (ρ S a)
  let n := nativeHolomorphicNormalResidue T₀ q w
  have hp (z : normalZeroOpen T₀) (v₀ : Fin q → N) :
      holomorphicFormPointEvaluation q z (fun j => (OpenEquivalence.openTangentEquiv z).symm (v₀ j)) r =
      holomorphicFormPointEvaluation q z (fun j => (OpenEquivalence.openTangentEquiv z).symm (v₀ j)) n := by
    let y₀ := d.symm z
    let p₀ := x A f S y₀
    let t := d y₀
    let a₀ := ((num A g hg q).val.app (op S) a)
    let n₀ : Fin (q+1) → N × ℂ := Fin.cons (0,1) (fun k => (v₀ k,0))
    have hSrc := holomorphicOpenDiffeomorphPointReadout_on_source e (q+1) p₀ n₀ a₀
    have hTgt := holomorphicOpenDiffeomorphPointReadout_on_source d q y₀ v₀ (ρ S a)
    have h := hTgt.symm.trans ((hh y₀ v₀).symm.trans hSrc)
    have he' : e p₀ = ⟨(t.val,0),t.property⟩ := Subtype.ext (he y₀)
    rw [he'] at h
    have hNorm := nativeHolomorphicNormalResidue_eval T₀ q w t v₀
    have hFinal := h.trans hNorm.symm
    have ht : t = z := d.apply_symm_apply z
    let pr (u : normalZeroOpen T₀) := holomorphicFormPointEvaluation q u
      (fun j => (OpenEquivalence.openTangentEquiv u).symm (v₀ j)) r
    let pn (u : normalZeroOpen T₀) := holomorphicFormPointEvaluation q u
      (fun j => (OpenEquivalence.openTangentEquiv u).symm (v₀ j)) n
    have hpT : pr t = pn t := hFinal
    exact (congrArg pr ht.symm).trans (hpT.trans (congrArg pn ht))
  apply HolomorphicPullback.inclusion_injective q
  ext z v₀
  let a₀ := fun j => (OpenEquivalence.openTangentEquiv z) (v₀ j)
  have hEq : (fun j => (OpenEquivalence.openTangentEquiv z).symm (a₀ j)) = v₀ :=
    funext (fun j => (OpenEquivalence.openTangentEquiv z).symm_apply_apply (v₀ j))
  have h := hp z a₀
  rw [hEq] at h
  exact h

#print axioms analyticResidueSectionReadout_normal

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
