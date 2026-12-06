import MumfordUpstream.CubicWitnessCommonModification
import MumfordUpstream.CubicToricFlatHigherDirectImage
import Mumford.CubicToricRelaxedPole

/-! The six coefficient sheaves have vanishing first and second higher
direct images on both pointed Cartesian charts of the compact modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicToricFlatHigherDirectImage
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (j : Fin 2)

theorem witnessCompactModification_commonNewton_higherDirectImages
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
          let N := (SheafOfModules.toSheaf Y.ringCatSheaf).obj
            ((Scheme.Modules.pullback b).obj (zeroPoleCoefficient k))
          let P := TopCat.Sheaf.pushforward AddCommGrpCat π.base
          IsZero ((P.rightDerived 1).obj N) ∧ IsZero ((P.rightDerived 2).obj N)) ∧
        (∀ k : Fin 5,
          let N := (SheafOfModules.toSheaf Y.ringCatSheaf).obj
            ((Scheme.Modules.pullback b).obj (simplePoleCoefficient k))
          let P := TopCat.Sheaf.pushforward AddCommGrpCat π.base
          IsZero ((P.rightDerived 1).obj N)) := by
  obtain ⟨d,a,b,ha,hb,hf,hg,_,hp⟩ :=
    witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  let f : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
  let I : Ideal B := ampleMonomialIdeal.map f
  let Y : Scheme := @ReesGrading.Construction.affineBlowup B inferInstance I
  let π : Y ⟶ Spec (CommRingCat.of B) := @ReesGrading.Construction.affineBlowupToSpec B inferInstance I
  let fSpec : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom f)
  letI : Etale fSpec := hf
  refine ⟨d,Y,π,a,b,ha,hb,hf,hg,hp,⟨fun k => ?_,fun k => ?_⟩⟩
  · exact ⟨zeroPole_flatPullback_higherDirectImage_one_zero (g := fSpec) hb k,
      zeroPole_flatPullback_higherDirectImage_two_zero (g := fSpec) hb k⟩
  · exact rayHeight_flatPullback_higherDirectImage_zero (g := fSpec) hb (simplePoleHeight k) 0
      (witnessToricSimplePoleCoefficient_H1_zero k)

#print axioms witnessCompactModification_commonNewton_higherDirectImages

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
