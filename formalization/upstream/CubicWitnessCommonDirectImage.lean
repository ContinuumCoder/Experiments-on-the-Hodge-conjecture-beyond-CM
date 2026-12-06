import MumfordUpstream.CubicToricZeroPoleFlatDirectImage
import MumfordUpstream.CubicWitnessCommonVanishing

/-! The six zero-pole coefficient modules on the compact pointed charts
have free direct image and vanishing first and second higher direct images. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicToricZeroPoleFlatDirectImage
open MumfordUpstream.CubicToricFlatHigherDirectImage
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (j : Fin 2)

/-- The actual pointed Cartesian charts over both compact centers give
the direct images of all six pulled-back zero-pole coefficient sheaves. -/
theorem witnessCompactModification_commonNewton_zeroPoleDirectImages
    (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    ∃ d : NewtonAmbientRing,
      let M := witnessCompactModification h₀ h₁ hA hdet D hD
      let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
      let f : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
      let g : NewtonAmbientRing →+* B := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
      let fSpec : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom f)
      let gSpec : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom g)
      ∃ (Y : Scheme) (π : Y ⟶ Spec (CommRingCat.of B))
        (a : Y ⟶ M.globalModel) (b : Y ⟶ witnessNewtonScheme),
        IsPullback a π M.toBase (gSpec ≫ witnessFiniteAffineEmbedding) ∧
        IsPullback b π witnessNewtonToAmbient fSpec ∧ Etale fSpec ∧ Etale gSpec ∧
        (∃ point : B →+* ℂ, point.comp f = eval (0 : Fin 5 → ℂ) ∧
          point.comp g = eval (actualFramedCenter (witnessRows ℂ) 8 j)) ∧
        (∀ k : Fin 6,
          let N := (Scheme.Modules.pullback b).obj (zeroPoleCoefficient k)
          let F := TopCat.Sheaf.pushforward AddCommGrpCat π.base
          let N₀ := (SheafOfModules.toSheaf Y.ringCatSheaf).obj N
          Nonempty ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B B) ≅
            (Scheme.Modules.pushforward π).obj N) ∧
          IsZero ((F.rightDerived 1).obj N₀) ∧ IsZero ((F.rightDerived 2).obj N₀)) := by
  obtain ⟨d, Y, π, a, b, ha, hb, hf, hg, hp, hz, _⟩ :=
    witnessCompactModification_commonNewton_higherDirectImages h₀ h₁ hA hdet D j hD
  refine ⟨d, Y, π, a, b, ha, hb, hf, hg, hp, fun k => ?_⟩
  let := hf
  exact ⟨⟨zeroPoleCoefficientFlatDirectImageIso hb k⟩, hz k⟩

#print axioms witnessCompactModification_commonNewton_zeroPoleDirectImages

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
