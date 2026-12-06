import MumfordUpstream.HolomorphicChartPointReadout

/-! Point evaluation through a diffeomorphism of actual open
submanifolds, without extending either chart beyond its domain. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open TopologicalSpace Topology Set CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.Analysis.DifferentialForms.Manifold
open MumfordUpstream.LogarithmicMeridian
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {E F M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {U : Opens M} {V : Opens F} (e : Diffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) U V ∞)

private def preimageInRange (B : Opens M) : Opens V :=
  ⟨(fun y : V => (e.symm y).val) ⁻¹' (B : Set M), B.isOpen.preimage (continuous_subtype_val.comp e.symm.continuous)⟩

def openDiffeomorphImage (B : Opens M) : Opens F :=
  ⟨(Subtype.val : V → F) '' (preimageInRange e B : Set V),
    V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (preimageInRange e B).isOpen⟩

theorem openDiffeomorphImage_le (B : Opens M) : openDiffeomorphImage e B ≤ V := by
  rintro y ⟨z,_,rfl⟩
  exact z.property

private theorem mem_openDiffeomorphImage_iff {B : Opens M} (y : V) :
    y.val ∈ openDiffeomorphImage e B ↔ (e.symm y).val ∈ B := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact (Subtype.ext he : z = y) ▸ hz
  · exact fun hy => ⟨y,hy,rfl⟩

def openDiffeomorphInverse (B : Opens M) : openDiffeomorphImage e B → B :=
  fun y =>
    let z := Opens.inclusion (openDiffeomorphImage_le e B) y
    ⟨(e.symm z).val,(mem_openDiffeomorphImage_iff e z).mp y.property⟩

theorem openDiffeomorphInverse_smooth (B : Opens M) :
    ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ (openDiffeomorphInverse e B) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  let j := Opens.inclusion (openDiffeomorphImage_le e B)
  have h₀ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have h₁ : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ j := contMDiff_inclusion (openDiffeomorphImage_le e B)
  exact h₀.comp (e.symm.contMDiff.comp h₁)

private abbrev v₀ := openDiffeomorphInverse e
private abbrev hv := openDiffeomorphInverse_smooth e

def openDiffeomorphReadoutPoint (B : Opens M) (x : U) (hx : x.val ∈ B) : openDiffeomorphImage e B :=
  ⟨(e x).val,(mem_openDiffeomorphImage_iff e (e x)).mpr
    ((congrArg Subtype.val (e.symm_apply_apply x)).symm ▸ hx)⟩

/-- A native holomorphic form evaluated after an actual open inverse. -/
def holomorphicOpenDiffeomorphPointReadout (B : Opens M) (n : ℕ) (x : U) (hx : x.val ∈ B)
    (v : Fin n → F) : DeRhamComplex.forms E B n →+ ℂ :=
  let y := openDiffeomorphReadoutPoint e B x hx
  (holomorphicFormPointEvaluation n y (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))).comp
    (HolomorphicPullback.pullback (v₀ e B) (hv e B) n).toAddMonoidHom

theorem holomorphicOpenDiffeomorphPointReadout_smul (B : Opens M) (n : ℕ) (x : U) (hx : x.val ∈ B)
    (v : Fin n → F) (g : C^∞⟮𝓘(ℂ,E), B; 𝓘(ℂ), ℂ⟯) (a : DeRhamComplex.forms E B n) :
    holomorphicOpenDiffeomorphPointReadout e B n x hx v (g • a) =
      g ⟨x.val,hx⟩ * holomorphicOpenDiffeomorphPointReadout e B n x hx v a := by
  let y := openDiffeomorphReadoutPoint e B x hx
  let b := holomorphicFormPointEvaluation n y (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))
  let r := HolomorphicPullback.pullback (v₀ e B) (hv e B) n
  change b (r (g • a)) = g ⟨x.val,hx⟩ * b (r a)
  have h₀ := ManifoldHolomorphicModules.pullback_function_smul (v₀ e B) (hv e B) n g a
  have h₁ := holomorphicFormPointEvaluation_smul n y
    (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))
    (g.comp ⟨v₀ e B,hv e B⟩) (r a)
  have h₂ : g.comp ⟨v₀ e B,hv e B⟩ y = g ⟨x.val,hx⟩ :=
    congrArg g (Subtype.ext (congrArg (fun z : U => z.val) (e.symm_apply_apply x)))
  exact (congrArg b h₀).trans (h₁.trans (congrArg (· * b (r a)) h₂))

variable [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]

theorem holomorphicOpenDiffeomorphPointReadout_on_source
    (n : ℕ) (x : U) (v : Fin n → F) (a : DeRhamComplex.forms E U n) :
    holomorphicOpenDiffeomorphPointReadout e U n x x.property v a =
      holomorphicFormPointEvaluation n (e x)
        (fun i => (OpenEquivalence.openTangentEquiv (e x)).symm (v i))
        (HolomorphicPullback.pullback e.symm e.symm.contMDiff n a) := by
  let W := openDiffeomorphImage e U
  let k : W ≤ V := openDiffeomorphImage_le e U
  let q := Opens.inclusion k
  let hq := contMDiff_inclusion (I := 𝓘(ℂ,F)) (n := ∞) k
  let y := openDiffeomorphReadoutPoint e U x x.property
  let b := HolomorphicPullback.pullback e.symm e.symm.contMDiff n a
  have hB : HolomorphicPullback.pullback (openDiffeomorphInverse e U)
      (openDiffeomorphInverse_smooth e U) n a = HolomorphicPullback.pullback q hq n b :=
    HolomorphicPullback.pullback_comp q hq e.symm e.symm.contMDiff n a
  change holomorphicFormPointEvaluation n y (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))
    (HolomorphicPullback.pullback (openDiffeomorphInverse e U) (openDiffeomorphInverse_smooth e U) n a) = _
  rw [hB]
  exact holomorphicModelPointEvaluation_restrict k n b y v

theorem holomorphicOpenDiffeomorphPointReadout_restrict {B C : Opens M} (k : B ≤ C)
    (n : ℕ) (x : U) (hx : x.val ∈ B) (v : Fin n → F) (a : DeRhamComplex.forms E C n) :
    holomorphicOpenDiffeomorphPointReadout e B n x hx v
      (HolomorphicPullback.pullback (Opens.inclusion k)
        (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) k) n a) =
      holomorphicOpenDiffeomorphPointReadout e C n x (k hx) v a := by
  let k' : openDiffeomorphImage e B ≤ openDiffeomorphImage e C := fun _ hz => by
    obtain ⟨z,hz,rfl⟩ := hz
    exact ⟨z,k hz,rfl⟩
  let f := v₀ e B
  let g := v₀ e C
  let hf := hv e B
  let hg := hv e C
  let u := Opens.inclusion k
  let p := Opens.inclusion k'
  let hu := contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) k
  let hp := contMDiff_inclusion (I := 𝓘(ℂ,F)) (n := ∞) k'
  let r := HolomorphicPullback.pullback g hg n a
  let y := openDiffeomorphReadoutPoint e B x hx
  have hfg : HolomorphicPullback.pullback f hf n (HolomorphicPullback.pullback u hu n a) =
      HolomorphicPullback.pullback p hp n r := by
    rw [← HolomorphicPullback.pullback_comp f hf u hu,
      ← HolomorphicPullback.pullback_comp p hp g hg]
    rfl
  change holomorphicFormPointEvaluation n y
    (fun i => (OpenEquivalence.openTangentEquiv y).symm (v i))
    (HolomorphicPullback.pullback f hf n (HolomorphicPullback.pullback u hu n a)) = _
  rw [hfg]
  exact holomorphicModelPointEvaluation_restrict k' n r y v

#print axioms holomorphicOpenDiffeomorphPointReadout_smul
#print axioms holomorphicOpenDiffeomorphPointReadout_restrict
#print axioms holomorphicOpenDiffeomorphPointReadout_on_source

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
