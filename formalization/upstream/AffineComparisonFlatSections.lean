import MumfordUpstream.AffineFlatModuleSections
import MumfordUpstream.AffineCoverDirectImageComparison
import Mathlib.RingTheory.Finiteness.Descent

/-! Comparing a Cartesian chart with a model having finite flat
global sections descends both properties to its affine image. -/

namespace MumfordUpstream.AffineCoverDirectImageComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open MumfordUpstream.CartesianAffineRefinement
open MumfordUpstream.AffineFlatModuleCohomology
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.GlobalSectionsFunctor
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {X S X' S' : Scheme.{0}} {π : X ⟶ S} {π' : X' ⟶ S'}
  (M : X.Modules) (N : X'.Modules)

theorem flat_finiteSections_of_comparisonChart [S.IsSeparated] [X.IsSeparated]
    [QuasiCompact π] [M.IsQuasicoherent]
    (c : ComparisonChart (π := π) (π' := π') M N)
    (V : S.Opens) (hV : IsAffineOpen V) (hle : V ≤ c.imageOpen)
    (hN : ∀ ⦃T Y : Scheme.{0}⦄ [IsAffine T] (g : T ⟶ S') [Flat g]
      (b : Y ⟶ X') (ρ : Y ⟶ T), IsPullback b ρ π' g →
      let Q := (coefficientGlobalSectionsFunctor ρ.appTop.hom).obj ((Scheme.Modules.pullback b).obj N)
      Module.Flat Γ(T, ⊤) Q ∧ Module.Finite Γ(T, ⊤) Q) :
    let P := (coefficientGlobalSectionsFunctor (π ∣_ V).appTop.hom).obj (M.restrict (π ⁻¹ᵁ V).ι)
    Module.Flat Γ(V.toScheme, ⊤) P ∧ Module.Finite Γ(V.toScheme, ⊤) P := by
  let U := c.g ⁻¹ᵁ V
  let j := (c.ρ ⁻¹ᵁ U).ι
  let v := (π ⁻¹ᵁ V).ι
  let g₀ := c.g ∣_ V
  let g₁ := U.ι ≫ c.g'
  let ρ₀ := c.ρ ∣_ U
  let : IsAffine c.T := c.affine
  let : IsAffine V.toScheme := hV
  let : IsAffine U.toScheme := affine_preimage_of_affine_source c.g V hV
  let : Flat c.g := c.flat
  let : Flat c.g' := c.flat'
  let : Flat g₀ := inferInstanceAs (Flat (c.g ∣_ V))
  let : Flat g₁ := inferInstanceAs (Flat (U.ι ≫ c.g'))
  let : Surjective g₀ := surjective_morphismRestrict_of_le_range c.g V hle
  let : CompactSpace (π ⁻¹ᵁ V).toScheme :=
    isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage (f := π) (V : Set S) V.isOpen hV.isCompact)
  let : ((π ⁻¹ᵁ V).toScheme).IsSeparated := ⟨by rw [← terminal.comp_from v]; infer_instance⟩
  obtain ⟨a₀,h₀,ha₀⟩ := exists_restrictCartesian c.leftSquare V
  have h₁ : IsPullback (j ≫ c.b) ρ₀ π' g₁ :=
    (isPullback_morphismRestrict c.ρ U).flip.paste_horiz c.rightSquare
  let K := Scheme.Modules.pullback a₀
  let J := Scheme.Modules.pullback j
  let e : K.obj (M.restrict v) ≅ (Scheme.Modules.pullback (j ≫ c.b)).obj N :=
    K.mapIso ((Scheme.Modules.restrictFunctorIsoPullback v).app M) ≪≫
    (Scheme.Modules.pullbackComp a₀ v).app M ≪≫
    (Scheme.Modules.pullbackCongr ha₀).app M ≪≫
    (Scheme.Modules.pullbackComp j c.a).symm.app M ≪≫
    J.mapIso c.coeff ≪≫ (Scheme.Modules.pullbackComp j c.b).app N
  let P := (coefficientGlobalSectionsFunctor (π ∣_ V).appTop.hom).obj (M.restrict v)
  let R := Γ(V.toScheme, ⊤)
  let B := Γ(U.toScheme, ⊤)
  let QB := coefficientGlobalSectionsFunctor ρ₀.appTop.hom
  let Q := QB.obj ((Scheme.Modules.pullback (j ≫ c.b)).obj N)
  let : Algebra R B := g₀.appTop.hom.toAlgebra
  have hf : Module.FaithfullyFlat R B :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g₀).mp ⟨inferInstance,inferInstance⟩)
  let : Module.FaithfullyFlat R B := hf
  let E := (flatAffineModuleSectionsIso h₀ (M.restrict v) ≪≫ QB.mapIso e).toLinearEquiv
  have EB : B ⊗[R] P ≃ₗ[B] Q := E
  obtain ⟨hFlat,hFinite⟩ := hN g₁ (j ≫ c.b) ρ₀ h₁
  let : Module.Flat B Q := hFlat
  let : Module.Finite B Q := hFinite
  let : Module.Flat B (B ⊗[R] P) := Module.Flat.of_linearEquiv EB
  let : Module.Finite B (B ⊗[R] P) := Module.Finite.equiv EB.symm
  exact ⟨Module.Flat.of_flat_tensorProduct R P B,Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B⟩

#print axioms flat_finiteSections_of_comparisonChart

end
end MumfordUpstream.AffineCoverDirectImageComparison
