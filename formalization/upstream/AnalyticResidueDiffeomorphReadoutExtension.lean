import MumfordUpstream.HolomorphicOpenDiffeomorphPointReadout
import MumfordUpstream.AffineAnalyticLogSectionEvaluation
import MumfordUpstream.AffineAnalyticCartierNumeratorSections
import MumfordUpstream.NativeHolomorphicExteriorPullback
import MumfordUpstream.NativeNormalResiduePointEvaluation

/-! The actual pointwise residue on a closed affine chart is
determined on arbitrary analytic sections by the algebraic generators. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.AffineNativeForms
open MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineComplexScheme A).left] [Smooth (affineComplexScheme A).hom]
  (g : A) (hg : IsRegular g) {ι : Type} [Fintype ι] [LinearOrder ι]
  (b : Basis ι A Ω[A⁄ℂ]) (j : ι) (hd : D ℂ A g = b j)
  {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom] (f : X ⟶ affineComplexScheme A)
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  [FiniteDimensional ℝ N] [FiniteDimensional ℂ N]

private abbrev Z := affineComplexScheme A
private abbrev T := schemeComplexPoints (Z A)
private abbrev H := StructureMorphism.analyticHolomorphicStructureSheaf (Z A)
private abbrev L (q : ℕ) := affineCartierLogModule A (q+1) g hg
private abbrev M (q : ℕ) := (StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)).obj (L A g hg q)
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev P := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
private abbrev Dₕ (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
private abbrev Aₕ (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf (Z A) q
local instance diffeomorphResidueAffineIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (affineComplexScheme A).left)
local instance diffeomorphResidueAffineSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (affineComplexScheme A).hom)
private abbrev num (q : ℕ) := affineAnalyticCartierNumerator A g (q+1) hg

variable (q : ℕ) (ρ : M A g hg q ⟶ (P A f).obj (Dₕ (X := X) q))
  (S : Opens (T A)) (T₀ : Opens (N × ℂ)) (T₁ : Opens N)
  (e : Diffeomorph 𝓘(ℂ,E (Z A)) 𝓘(ℂ,N × ℂ) S T₀ ∞)
  (e' : Diffeomorph 𝓘(ℂ,E X) 𝓘(ℂ,N) (preimageOpen f S) T₁ ∞)
  (y : preimageOpen f S) (v : Fin q → N)

private abbrev x : S := ⟨schemeComplexPoints.map f y.val,y.property⟩
private abbrev aEval (V : Opens (T A)) (hV : (x A f S y).val ∈ V) :=
  holomorphicOpenDiffeomorphPointReadout e V (q+1) (x A f S y) hV
    (Fin.cons ((0,1) : N × ℂ) (fun k => (v k,0)))
private abbrev rEval (V : Opens (T A)) (hV : (x A f S y).val ∈ V) :=
  holomorphicOpenDiffeomorphPointReadout e' (preimageOpen f V) q y hV v

def analyticResidueNumeratorPoint (V : Opens (T A)) (hV : (x A f S y).val ∈ V) :
    (M A g hg q).val.obj (op V) →+ ℂ :=
  (aEval A f q S T₀ e y v V hV).comp (((num A g hg q).val.app (op V)).hom.toAddMonoidHom)
def analyticResidueTargetPoint (V : Opens (T A)) (hV : (x A f S y).val ∈ V) :
    (M A g hg q).val.obj (op V) →+ ℂ :=
  (rEval A f q S T₁ e' y v V hV).comp ((ρ.val.app (op V)).hom.toAddMonoidHom)

local notation "aReadout" => analyticResidueNumeratorPoint
local notation "rReadout" => analyticResidueTargetPoint

include hd in
theorem analyticResidueDiffeomorphReadout_eq_of_units
    (hUnit : ∀ (V : Opens (T A)), V ≤ S → ∀ (hV : (x A f S y).val ∈ V) (w : (L A g hg q).val.obj (op ⊤)),
      aReadout A g hg f q S T₀ e y v V hV (analyticUnitSectionOn (Z A) V w) =
        rReadout A g hg f q ρ S T₁ e' y v V hV (analyticUnitSectionOn (Z A) V w))
    (a : (M A g hg q).val.obj (op S)) :
    aReadout A g hg f q S T₀ e y v S (x A f S y).property a =
      rReadout A g hg f q ρ S T₁ e' y v S (x A f S y).property a := by
  let x₀ := x A f S y
  let ev (V : Opens (T A)) (hV : x₀.val ∈ V) (c : (H A).obj.obj (op V)) :=
    (show C^∞⟮𝓘(ℂ,E (Z A)), V; 𝓘(ℂ), ℂ⟯ from c) ⟨x₀.val,hV⟩
  let p (V : Opens (T A)) (_ : V ≤ S) (hV : x₀.val ∈ V) := aReadout A g hg f q S T₀ e y v V hV
  let r (V : Opens (T A)) (_ : V ≤ S) (hV : x₀.val ∈ V) := rReadout A g hg f q ρ S T₁ e' y v V hV
  let N := num A g hg q
  let L₀ := M A g hg q
  apply analyticPrincipalLogSectionEvaluation_eq_of_units A q g hg b j hd x₀.val S ev p r
  · intro V W k hW hV a
    let ar := aEval A f q S T₀ e y v V hV
    have h := PresheafOfModules.naturality_apply N.val k.op a
    change ar (N.val.app (op V) (L₀.val.map k.op a)) =
      aEval A f q S T₀ e y v W (k.le hV) (N.val.app (op W) a)
    exact (congrArg ar h).trans (holomorphicOpenDiffeomorphPointReadout_restrict e k.le
      (q+1) x₀ hV _ (N.val.app (op W) a))
  · intro V W k hW hV a
    let rr := rEval A f q S T₁ e' y v V hV
    let k' : preimageOpen f V ≤ preimageOpen f W := fun _ hz => k.le hz
    have h := PresheafOfModules.naturality_apply ρ.val k.op a
    change ρ.val.app (op V) (L₀.val.map k.op a) =
      (Dₕ (X := X) q).val.map (homOfLE k').op (ρ.val.app (op W) a) at h
    change rr (ρ.val.app (op V) (L₀.val.map k.op a)) =
      rEval A f q S T₁ e' y v W (k.le hV) (ρ.val.app (op W) a)
    exact (congrArg rr h).trans (holomorphicOpenDiffeomorphPointReadout_restrict e' k' q y hV v (ρ.val.app (op W) a))
  · intro V _ hV c a
    let ar := aEval A f q S T₀ e y v V hV
    change ar (N.val.app (op V) (c • a)) = ev V hV c * ar (N.val.app (op V) a)
    exact (congrArg ar ((N.val.app (op V)).hom.map_smul c a)).trans
      (holomorphicOpenDiffeomorphPointReadout_smul e V (q+1) x₀ hV _ c (N.val.app (op V) a))
  · intro V _ hV c a
    let rr := rEval A f q S T₁ e' y v V hV
    let c' : C^∞⟮𝓘(ℂ,E X), preimageOpen f V; 𝓘(ℂ), ℂ⟯ :=
      (ModulePushforwardSquare.analyticHolomorphicStructurePullback f).hom.app (op V) c
    let u : DeRhamComplex.forms (E X) (preimageOpen f V) q := ρ.val.app (op V) a
    have hu : (show DeRhamComplex.forms (E X) (preimageOpen f V) q from ρ.val.app (op V) (c • a)) =
      c' • u := (ρ.val.app (op V)).hom.map_smul c a
    have hc : c' ⟨y.val,hV⟩ = ev V hV c :=
      ModulePushforwardSquare.analyticHolomorphicStructurePullback_apply f V c ⟨y.val,hV⟩
    change rr (ρ.val.app (op V) (c • a)) = ev V hV c * rr u
    exact (congrArg rr hu).trans ((holomorphicOpenDiffeomorphPointReadout_smul e' (preimageOpen f V)
      q y hV v c' u).trans (congrArg (· * rr u) hc))
  · exact hUnit

#print axioms analyticResidueDiffeomorphReadout_eq_of_units

theorem analyticResidueDiffeomorphReadout_normal
    (eD : Diffeomorph 𝓘(ℂ,E X) 𝓘(ℂ,N) (preimageOpen f S) (normalZeroOpen T₀) ∞)
    (he : ∀ z : preimageOpen f S, (e (x A f S z)).val = ((eD z).val,0))
    (a : (M A g hg q).val.obj (op S))
    (hh : ∀ (y₀ : preimageOpen f S) (v₀ : Fin q → N),
      aReadout A g hg f q S T₀ e y₀ v₀ S (x A f S y₀).property a =
        rReadout A g hg f q ρ S (normalZeroOpen T₀) eD y₀ v₀ S (x A f S y₀).property a) :
    HolomorphicPullback.pullback eD.symm eD.symm.contMDiff q (ρ.val.app (op S) a) =
      nativeHolomorphicNormalResidue T₀ q
        (HolomorphicPullback.pullback e.symm e.symm.contMDiff (q+1) ((num A g hg q).val.app (op S) a)) := by
  let w := HolomorphicPullback.pullback e.symm e.symm.contMDiff (q+1) ((num A g hg q).val.app (op S) a)
  let r := HolomorphicPullback.pullback eD.symm eD.symm.contMDiff q (ρ.val.app (op S) a)
  let n := nativeHolomorphicNormalResidue T₀ q w
  have hp (z : normalZeroOpen T₀) (v₀ : Fin q → N) :
      holomorphicFormPointEvaluation q z (fun j => (OpenEquivalence.openTangentEquiv z).symm (v₀ j)) r =
      holomorphicFormPointEvaluation q z (fun j => (OpenEquivalence.openTangentEquiv z).symm (v₀ j)) n := by
    let y₀ := eD.symm z
    let p₀ := x A f S y₀
    let t := (eD y₀)
    let a₀ := ((num A g hg q).val.app (op S) a)
    let n₀ : Fin (q+1) → N × ℂ := Fin.cons (0,1) (fun k => (v₀ k,0))
    have hSrc := holomorphicOpenDiffeomorphPointReadout_on_source e (q+1) p₀ n₀ a₀
    have hTgt := holomorphicOpenDiffeomorphPointReadout_on_source eD q y₀ v₀
      (ρ.val.app (op S) a)
    have h := hTgt.symm.trans ((hh y₀ v₀).symm.trans hSrc)
    have he' : e p₀ = ⟨(t.val,0),t.property⟩ := Subtype.ext (he y₀)
    rw [he'] at h
    have hNorm := nativeHolomorphicNormalResidue_eval T₀ q w t v₀
    have hFinal := h.trans hNorm.symm
    have ht : t = z := eD.apply_symm_apply z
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

#print axioms analyticResidueDiffeomorphReadout_normal

include hd in
theorem analyticResidueDiffeomorphReadout_normal_of_units
    (eD : Diffeomorph 𝓘(ℂ,E X) 𝓘(ℂ,N) (preimageOpen f S) (normalZeroOpen T₀) ∞)
    (he : ∀ z : preimageOpen f S, (e (x A f S z)).val = ((eD z).val,0))
    (hUnit : ∀ (y₀ : preimageOpen f S) (v₀ : Fin q → N) (B : Opens (T A)), B ≤ S →
      ∀ (hB : (x A f S y₀).val ∈ B) (w : (L A g hg q).val.obj (op ⊤)),
      aReadout A g hg f q S T₀ e y₀ v₀ B hB (analyticUnitSectionOn (Z A) B w) =
        rReadout A g hg f q ρ S (normalZeroOpen T₀) eD y₀ v₀ B hB (analyticUnitSectionOn (Z A) B w))
    (a : (M A g hg q).val.obj (op S)) :
    HolomorphicPullback.pullback eD.symm eD.symm.contMDiff q (ρ.val.app (op S) a) =
      nativeHolomorphicNormalResidue T₀ q
        (HolomorphicPullback.pullback e.symm e.symm.contMDiff (q+1) ((num A g hg q).val.app (op S) a)) := by
  apply analyticResidueDiffeomorphReadout_normal A g hg f q ρ S T₀ e eD he a
  intro y₀ v₀
  exact analyticResidueDiffeomorphReadout_eq_of_units A g hg b j hd f q ρ S
    T₀ (normalZeroOpen T₀) e eD y₀ v₀ (hUnit y₀ v₀) a

#print axioms analyticResidueDiffeomorphReadout_normal_of_units

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
