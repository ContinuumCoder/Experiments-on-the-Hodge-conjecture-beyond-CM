import MumfordUpstream.CubicNewtonRelaxedFourModule
import MumfordUpstream.CubicNewtonRelaxedGlobalSections
import MumfordUpstream.AffineComparisonFlatSections

/-! The sections of the relaxed four-form module form a free module
of rank five, including on affine flat Newton charts. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AffineFlatModuleCohomology MumfordUpstream.SchemeFiniteProductSections
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.GlobalSectionsFunctor
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

private abbrev X := witnessNewtonScheme
private abbrev S := ambientNewtonSpace
private abbrev A := NewtonAmbientRing
private abbrev R := Γ(S, ⊤)
private abbrev C := coefficientGlobalSectionsFunctor witnessNewtonToAmbient.appTop.hom

private def simpleGlobalSectionEquiv (k : Fin 5) :
    R ≃ₗ[R] C.obj (simplePoleCoefficient k) := by
  let e : R ≃+* A := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
  let F := simplePoleSectionLinearEquiv k
  refine { __ := e.toAddEquiv.trans F.toAddEquiv, map_smul' := ?_ }
  intro r s
  change F (e (r * s)) =
    witnessNewtonScheme.presheaf.map (𝟙 (op ⊤)) (witnessNewtonToAmbient.appTop r) • F (e s)
  have hid := ConcreteCategory.congr_hom (witnessNewtonScheme.presheaf.map_id (op ⊤))
    (witnessNewtonToAmbient.appTop r)
  have hr : newtonBaseSectionRingMap ⊤ (e r) = witnessNewtonToAmbient.appTop r := by
    have ht : witnessNewtonToAmbient.appLE ⊤ ⊤ le_top = witnessNewtonToAmbient.appTop :=
      witnessNewtonToAmbient.appLE_eq_app
    change witnessNewtonToAmbient.appLE ⊤ ⊤ le_top (e.symm (e r)) = witnessNewtonToAmbient.appTop r
    exact (ConcreteCategory.congr_hom ht _).trans
      (congrArg witnessNewtonToAmbient.appTop (e.symm_apply_apply r))
  calc
    _ = F (e r • e s) := congrArg F (map_mul e r s)
    _ = e r • F (e s) := F.map_smul (e r) (e s)
    _ = _ := congrArg (fun z : Γ(X, ⊤) => z • F (e s)) (hr.trans hid.symm)

private def shiftedGlobalSectionEquiv (k : Fin 5) :
    R ≃ₗ[R] C.obj (newtonShiftedFourCoefficient k) := by
  have he : shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1 = simplePoleHeight k := by
    funext p
    simp [shiftedPoleHeight,zeroPoleHeight,simplePoleHeight,oldBoundaryOffset]
  change R ≃ₗ[R] C.obj (RayHeight.witnessToricCoefficientModule (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex k)) 1))
  rw [he]
  exact simpleGlobalSectionEquiv k

variable (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
  (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)

private abbrev N := newtonRelaxedSimpleFour (normalizedLocalPolynomial κ δ f + G)
private abbrev T := ∏ᶜ newtonShiftedFourCoefficient

def newtonRelaxedFourGlobalSectionsEquiv : (Fin 5 → R) ≃ₗ[R] C.obj (N κ δ f G) := by
  let h₀ := LinearEquiv.piCongrRight shiftedGlobalSectionEquiv
  let e := sectionsEquiv newtonShiftedFourCoefficient (⊤ : X.Opens)
  let E : C.obj T ≃ₗ[R] (∀ i, C.obj (newtonShiftedFourCoefficient i)) := {
    __ := e.toAddEquiv
    map_smul' := by
      intro r x
      let a := X.presheaf.map (𝟙 (op ⊤)) (witnessNewtonToAmbient.appTop r)
      let x₀ : Γ(T,(⊤ : X.Opens)) := x
      change e (a • x₀) = a • e x₀
      exact e.map_smul a x₀ }
  exact h₀.trans (E.symm.trans ((C.mapIso (newtonRelaxedFourModuleIso κ δ f hκ ht G hG)).toLinearEquiv))

variable {V Y : Scheme.{0}} [IsAffine V] {a : Y ⟶ X} {b : Y ⟶ V} {g : V ⟶ S} [Flat g]

include hκ ht hG in
theorem newtonRelaxedFour_flat_sections (H : IsPullback a b witnessNewtonToAmbient g) :
    let Q := (coefficientGlobalSectionsFunctor b.appTop.hom).obj ((Scheme.Modules.pullback a).obj (N κ δ f G))
    Module.Flat Γ(V, ⊤) Q ∧ Module.Finite Γ(V, ⊤) Q := by
  let : IsAffine S := by unfold S ambientNewtonSpace; infer_instance
  let : QuasiCompact witnessNewtonToAmbient := inferInstance
  have hc : IsCompact (Set.univ : Set X) := by
    simpa using QuasiCompact.isCompact_preimage (f := witnessNewtonToAmbient) (Set.univ : Set S) isOpen_univ isCompact_univ
  let : CompactSpace X := ⟨hc⟩
  let e := newtonRelaxedFourModuleIso κ δ f hκ ht G hG
  let : T.IsQuasicoherent := product_isQuasicoherent newtonShiftedFourCoefficient
    (fun i => (coefficientLineBundle (shiftedPoleHeight (zeroPoleHeight (fourHeightIndex i)) 1)).isQuasicoherent)
  let : (N κ δ f G).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance
  let B := Γ(V, ⊤)
  let Q := (coefficientGlobalSectionsFunctor b.appTop.hom).obj ((Scheme.Modules.pullback a).obj (N κ δ f G))
  let : Algebra R B := g.appTop.hom.toAlgebra
  let E : B ⊗[R] (Fin 5 → R) ≃ₗ[B] Q :=
    (((ModuleCat.extendScalars g.appTop.hom).mapIso
      (newtonRelaxedFourGlobalSectionsEquiv κ δ f hκ ht G hG).toModuleIso) ≪≫
      flatAffineModuleSectionsIso H (N κ δ f G)).toLinearEquiv
  exact ⟨Module.Flat.of_linearEquiv E.symm,Module.Finite.equiv E⟩

#print axioms newtonRelaxedFourGlobalSectionsEquiv
#print axioms newtonRelaxedFour_flat_sections

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
