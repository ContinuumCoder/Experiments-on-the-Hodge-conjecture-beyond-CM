import MumfordUpstream.AffineAnalyticResidueComparison

/-! Comparison of the canonical closed-divisor residue numerator
with the analytic normal contraction on the actual affine chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] sectionAlgebra Smooth.SymbolPointwise.tangentNormedGroup
  Smooth.SymbolPointwise.tangentNormedSpace

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

private theorem smoothExteriorAt_coefficientMap
    {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (r : A →ₐ[ℂ] B)
    (φ : A →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B →ₐ[ℂ] C(N,ℂ)) (hψ : ∀ b : B, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (j : N → M) (hj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ j)
    (heval : ∀ a y, ψ (r a) y = φ a (j y))
    (q : ℕ) (x : N) (v : Fin q → TangentSpace 𝓘(ℝ,F) x) (η : ⋀[A]^q Ω[A⁄ℂ]) :
    letI : Algebra A B := r.toRingHom.toAlgebra
    letI : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => (r.commutes z).symm)
    smoothExteriorAt ψ hψ q x v (coefficientExteriorMap ℂ A B q η) =
      smoothExteriorAt φ hφ q (j x) (fun k => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j x (v k)) η := by
  letI : Algebra A B := r.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => (r.commutes z).symm)
  have hr : IsScalarTower.toAlgHom ℂ A B = r := by ext a; rfl
  have he := LinearMap.congr_fun (coefficientExteriorMap_restrict A B q) η
  change coefficientExteriorMap ℂ A B q η =
    OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham.formsMap
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ A B)) q η at he
  rw [hr] at he
  change Smooth.CochainMap.smoothFormMap ψ hψ q
      ((Exterior.Forms.exteriorFormsEquiv B q).symm (coefficientExteriorMap ℂ A B q η)) x v =
    Smooth.CochainMap.smoothFormMap φ hφ q ((Exterior.Forms.exteriorFormsEquiv A q).symm η)
      (j x) (fun k => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j x (v k))
  rw [he,smoothFormMap_kaehlerExterior_naturality ψ hψ φ hφ r j hj heval q η,
    Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (U : Y.left.affineOpens) {ι : Type} [Fintype ι] [LinearOrder ι]
  (c : AffineCrossingData Γ(Y.left,U.1) ι)
  (hg : conormalIdeal Y i (op U.1) = Ideal.span {c.g})

private abbrev A := Γ(Y.left,U.1)
private abbrev B := Γ((Over.mk (i ≫ Y.hom)).left,i ⁻¹ᵁ U.1)
private abbrev r := closedSectionAlgebraMap Y i U.1
private abbrev eqv := closedCartierSectionEquiv Y i U c.g hg

include hg in
private theorem strictEquation_maps_zero : r Y i U c.g = 0 := by
  change c.g ∈ conormalIdeal Y i (op U.1)
  rw [hg]
  exact Ideal.subset_span (by simp)

include hg in
private theorem strictEquation_covector_tangent
    (φ : A Y U →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : A Y U, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B Y i U →ₐ[ℂ] C(N,ℂ)) (hψ : ∀ b : B Y i U, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (j : N → M) (hj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ j)
    (heval : ∀ a y, ψ (r Y i U a) y = φ a (j y))
    (x : N) (v : TangentSpace 𝓘(ℝ,F) x) :
    Smooth.SymbolPointwise.functionCovector φ hφ c.g (j x)
      (fun _ => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j x v) = 0 := by
  have h := Smooth.FormNaturality.zeroFormMap_naturality ψ hψ φ hφ (r Y i U) j hj heval c.g
  have hd := congrArg Algebra.SmoothManifoldForm.d h
  rw [Algebra.SmoothManifoldForm.d_pullback j hj,strictEquation_maps_zero Y i U c hg,
    map_zero,map_zero] at hd
  have hdx := congrArg (fun a : Algebra.SmoothManifoldForm F N 1 => a x (fun _ => v)) hd
  rw [Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply] at hdx
  exact hdx.symm

/-- Off the auxiliary boundary, the residue of the actual algebraic
section is its analytic normal contraction with the same boundary
denominator. Under a holomorphic product chart with (g=z), the
vectors in this formula are the unit normal and tangential vectors. -/
theorem affineClosedResidue_normalContraction
    (φ : A Y U →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : A Y U, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B Y i U →ₐ[ℂ] C(N,ℂ)) (hψ : ∀ b : B Y i U, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (j : N → M) (hj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ j)
    (heval : ∀ a y, ψ (r Y i U a) y = φ a (j y))
    (q : ℕ) (x : N) (v : Fin q → TangentSpace 𝓘(ℝ,F) x)
    (n : TangentSpace 𝓘(ℝ,E) (j x))
    (h₀ : φ c.g (j x) = 0)
    (hn : Smooth.SymbolPointwise.functionCovector φ hφ c.g (j x) (fun _ => n) = 1)
    (htan : ∀ k, Smooth.SymbolPointwise.functionCovector φ hφ c.g (j x)
      (fun _ => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j x (v k)) = 0)
    (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t)) :
    (ψ (eqv Y i U c hg c.tStrict) x)⁻¹ *
        smoothExteriorAt ψ hψ q x v (affineClosedResidueNumerator Y i U c hg q w).val =
      (φ c.t (j x))⁻¹ *
        smoothExteriorAt φ hφ (q+1) (j x)
          (Fin.cons n (fun k => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j x (v k))) w.val := by
  obtain ⟨η,hη⟩ := residueRepresentative_exists c.frame c.normalIndex q c.g
    c.normalDerivative w.val
    (mem_logNumeratorLattice_mul c.frame (q+1) c.g c.t c.boundaryRegularOnStrict
      c.normalRegularOnBoundary w.val w.property).1
  have ht : ψ (eqv Y i U c hg c.tStrict) x = φ c.t (j x) :=
    (congrArg (fun b => ψ b x) (closedCartierSectionEquiv_mk Y i U c.g hg c.t)).trans
      (heval c.t x)
  rw [ht]
  apply congrArg ((φ c.t (j x))⁻¹ * ·)
  letI : Algebra (A Y U) (B Y i U) := (r Y i U).toRingHom.toAlgebra
  letI : IsScalarTower ℂ (A Y U) (B Y i U) :=
    IsScalarTower.of_algebraMap_eq (fun z => ((r Y i U).commutes z).symm)
  rw [affineClosedResidueNumerator_of_rep Y i U c hg q w η hη,
    smoothExteriorAt_coefficientMap (r Y i U) φ hφ ψ hψ j hj heval q x v η]
  exact (smoothExteriorAt_of_logResidueRepresentative φ hφ q (j x) c.g n _
    h₀ hn htan w.val η hη).symm

/-- The smooth closed immersion supplies the tangential vanishing
automatically. In a normalized transverse chart only the unit-normal
evaluation is needed to read the residue. -/
theorem affineClosedResidue_normalizedChart
    (φ : A Y U →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : A Y U, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B Y i U →ₐ[ℂ] C(N,ℂ)) (hψ : ∀ b : B Y i U, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (j : N → M) (hj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ j)
    (heval : ∀ a y, ψ (r Y i U a) y = φ a (j y))
    (q : ℕ) (x : N) (v : Fin q → TangentSpace 𝓘(ℝ,F) x)
    (n : TangentSpace 𝓘(ℝ,E) (j x))
    (hn : Smooth.SymbolPointwise.functionCovector φ hφ c.g (j x) (fun _ => n) = 1)
    (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t)) :
    (ψ (eqv Y i U c hg c.tStrict) x)⁻¹ *
        smoothExteriorAt ψ hψ q x v (affineClosedResidueNumerator Y i U c hg q w).val =
      (φ c.t (j x))⁻¹ *
        smoothExteriorAt φ hφ (q+1) (j x)
          (Fin.cons n (fun k => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j x (v k))) w.val := by
  have h₀ : φ c.g (j x) = 0 := by
    rw [← heval,strictEquation_maps_zero Y i U c hg,map_zero]
    rfl
  exact affineClosedResidue_normalContraction Y i U c hg φ hφ ψ hψ j hj heval q x v n h₀ hn
    (fun k => strictEquation_covector_tangent Y i U c hg φ hφ ψ hψ j hj heval x (v k)) w

#print axioms affineClosedResidue_normalContraction
#print axioms affineClosedResidue_normalizedChart

include hg in
/-- The tangential component of an actual logarithmic numerator vanishes
on the strict divisor. This is the coefficient condition that cancels
its normal denominator in a product chart. -/
theorem affineClosedLogNumerator_tangential_zero
    (φ : A Y U →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : A Y U, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B Y i U →ₐ[ℂ] C(N,ℂ)) (hψ : ∀ b : B Y i U, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (j : N → M) (hj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ j)
    (heval : ∀ a y, ψ (r Y i U a) y = φ a (j y))
    (q : ℕ) (x : N) (v : Fin (q+1) → TangentSpace 𝓘(ℝ,F) x)
    (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t)) :
    smoothExteriorAt φ hφ (q+1) (j x)
      (fun k => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j x (v k)) w.val = 0 := by
  obtain ⟨η,hη⟩ := residueRepresentative_exists c.frame c.normalIndex q c.g
    c.normalDerivative w.val
    (mem_logNumeratorLattice_mul c.frame (q+1) c.g c.t c.boundaryRegularOnStrict
      c.normalRegularOnBoundary w.val w.property).1
  letI : Algebra (A Y U) (B Y i U) := (r Y i U).toRingHom.toAlgebra
  letI : IsScalarTower ℂ (A Y U) (B Y i U) :=
    IsScalarTower.of_algebraMap_eq (fun z => ((r Y i U).commutes z).symm)
  obtain ⟨k,hk⟩ := hη
  have hEq : (algebraMap (A Y U) (B Y i U)) c.g = 0 := strictEquation_maps_zero Y i U c hg
  have hW : coefficientExteriorMap ℂ (A Y U) (B Y i U) (q+1) (logNumeratorMap q c.g η) =
      logNumeratorMap q ((algebraMap (A Y U) (B Y i U)) c.g)
        (coefficientExteriorMap ℂ (A Y U) (B Y i U) q η) :=
    LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B Y i U) q c.g) η
  have hZ : coefficientExteriorMap ℂ (A Y U) (B Y i U) (q+1) w.val = 0 := by
    rw [hk,map_add,map_smul,← algebraMap_smul (B Y i U),hEq,hW,hEq,zero_smul,add_zero]
    simp [logNumeratorMap]
    rfl
  rw [← smoothExteriorAt_coefficientMap (r Y i U) φ hφ ψ hψ j hj heval (q+1) x v,
    hZ,map_zero]

#print axioms affineClosedLogNumerator_tangential_zero

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
