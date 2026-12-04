import MumfordUpstream.MarkedWhitneyHypersurfaceFamily
import MumfordUpstream.HodgeFiltrationVariation
import MumfordUpstream.CubicAmbientAlgebraicAtlas

/-! The smooth projective direct-image input for polarizable
intersection Hodge modules on analytic hypersurface families. -/

namespace MumfordUpstream.SaitoProjectiveAnalyticIHVariation

open CategoryTheory Set Topology TopologicalSpace AlgebraicGeometry MvPolynomial
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.StratifiedProductFiber
open MumfordUpstream.HodgeFiltrationVariation
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The analytic atlas of a fixed projective ambient variety. Each
chart comes from an algebraic open immersion of affine space and a
complex-linear reindexing of its polynomial coordinates. -/
structure ProjectiveAlgebraicAtlas (M : Type) [TopologicalSpace M] (m : ℕ)
    [ChartedSpace (Fin m → ℂ) M] where
  algebraic : Over (Spec (.of ℂ))
  presentation : Nonempty (SmoothProjective.ProjectivePresentation algebraic.left algebraic.hom)
  points : M ≃ₜ schemeComplexPoints algebraic
  chart (c : OpenPartialHomeomorph M (Fin m → ℂ)) (hc : c ∈ atlas (Fin m → ℂ) M) :
    ∃ (ι : Type) (_ : Fintype ι) (L : (Fin m → ℂ) ≃L[ℂ] (ι → ℂ))
      (j : affineSchemeOver ℂ (MvPolynomial ι ℂ) ⟶ algebraic),
      IsOpenImmersion j.left ∧
        ∀ x ∈ c.target, points (c.symm x) =
          schemeComplexPoints.map j (affineSchemePointHomeomorph (MvPolynomial ι ℂ) (aeval (L x)))

variable {M : Type} [TopologicalSpace M] [T2Space M]

private def markedOpen (X : Set M) {r : ℕ} (p : Fin r → M) : Opens (TopCat.of X) :=
  ⟨((Subtype.val : X → M) ⁻¹' range p)ᶜ,((finite_range p).isClosed.preimage continuous_subtype_val).isOpen_compl⟩

abbrev markedIH (m : ℕ) (X : Set M) {r : ℕ} (p : Fin r → M) (k : ℕ) : ModuleCat.{0} ℚ :=
  rationalIntersectionCohomology (markedOpen X p).inclusion' (markedOpen X p).isOpenEmbedding (m-1) k

/-- The sign used by the Hodge module direct image is the map of the
actual marked Deligne pair induced by a global ambient symmetry. -/
def markedIHSign (m : ℕ) (X : Set M) {r : ℕ} (p : Fin r → M) (k : ℕ)
    (σ : M ≃ₜ M) (hX : ∀ x, x ∈ X ↔ σ x ∈ X) (hP : ∀ j, σ (p j) = p j) :
    ↥(markedIH m X p k) ≃ₗ[ℚ] ↥(markedIH m X p k) := by
  let E : TopCat.of X ≅ TopCat.of X := TopCat.isoOfHomeo (σ.subtype hX)
  have hU (x : X) : x ∈ markedOpen X p ↔ E.hom x ∈ markedOpen X p := by
    change x.val ∉ range p ↔ σ x.val ∉ range p
    apply not_congr
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(hP i).symm.trans (congrArg σ hi)⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,σ.injective ((hP i).trans hi)⟩
  let U : TopCat.of (markedOpen X p) ≅ TopCat.of (markedOpen X p) :=
    TopCat.isoOfHomeo ((σ.subtype hX).subtype hU)
  exact rationalIntersectionCohomologyHomeomorphism
    (markedOpen X p).inclusion' (markedOpen X p).inclusion'
    (markedOpen X p).isOpenEmbedding (markedOpen X p).isOpenEmbedding U E (by ext x; rfl) (m-1) k

private abbrev fibreSet {S : Set ℂ} (Y : Set (S × M)) (s : S) := {x : M | (s,x) ∈ Y}

/-- The absolute readout of the polarizable intersection Hodge module
on the actual Deligne cohomology of projective analytic hypersurfaces.
Only inputs with the indicated regular stratum are used by the
projective direct-image assertion. -/
def AbsoluteIntersectionHodgeReadout : Type 1 :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] {m : ℕ} [ChartedSpace (Fin m → ℂ) M],
    ProjectiveAlgebraicAtlas M m → (X : Set M) → {r : ℕ} → (p : Fin r → M) →
      Pure (markedIH m X p 4) 4

/-- Saito's projective direct-image and the transverse restriction of
intersection Hodge modules, in the situation with a smooth parameter
curve and a stratified topological product. The pure structures in
the output are the readouts of the fibre intersection Hodge modules.
The negative subvariation is the image of the involution projector.

References: Saito, Modules de Hodge Polarisables, Theorem 5.3.1.
Fernández de Bobadilla–Pallarés–Saito, Constant coefficient and
intersection complex L-classes of projective varieties, Lemma 5.1. -/
def SaitoAnalyticProjectiveIHDirectImage (H : AbsoluteIntersectionHodgeReadout) : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {m : ℕ}
    [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M]
    (A : ProjectiveAlgebraicAtlas M m) {S : Set ℂ} {Y : Set (S × M)} {r : ℕ} (p : S → Fin r → M),
    MarkedWhitneyCharts (m := m) S Y p →
    (∀ s, ∃ U : Opens (TopCat.of S), s ∈ U ∧
      Nonempty (StratifiedProductChart (markedProjection Y) (markedRegularSet p) s U)) →
    (σ : M ≃ₜ M) → ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω σ →
    Function.Involutive σ → (hX : ∀ (s : S) x, x ∈ fibreSet Y s ↔ σ x ∈ fibreSet Y s) →
    (hP : ∀ (s : S) (i : Fin r), σ (p s i) = p s i) →
      Nonempty (PureIHVariationWithSign
        (fun s : S => ↥(markedIH m (fibreSet Y s) (p s) 4)) 4
        (fun s : S => H A (fibreSet Y s) (p s))
        (fun s : S => markedIHSign m (fibreSet Y s) (p s) 4 σ (hX s) (hP s)))

end
end MumfordUpstream.SaitoProjectiveAnalyticIHVariation
