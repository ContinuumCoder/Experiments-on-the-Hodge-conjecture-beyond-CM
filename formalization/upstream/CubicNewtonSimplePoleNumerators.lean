import MumfordUpstream.CubicNewtonRelaxedGlobalSections
import MumfordUpstream.CubicNewtonRelaxedFourSections

/-! A global ordinary numerator on the Newton modification determines
the simple-pole coefficient with the same Laurent expansion. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial TopologicalSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev X := witnessNewtonScheme
private abbrev h₀ (k : Fin 5) := zeroPoleHeight (fourHeightIndex k)
private abbrev h₁ (k : Fin 5) := simplePoleHeight k
private abbrev W (a : Fin 29) := openFace (maximalFace a)
private abbrev r (h : RayHeight.RayHeight) (a : Fin 29) :=
  newtonBaseSectionRestriction h (le_top : W a ≤ ⊤)
private abbrev expansion (h : RayHeight.RayHeight) (a : Fin 29) (s : NewtonBaseSection h (⊤ : X.Opens)) :=
  RayHeight.toricCoefficientSectionExpansion h (maximalFace a) (r h a s)

theorem exists_simplePoleSection_of_zeroPoleSection (k : Fin 5)
    (s : NewtonBaseSection (h₀ k) (⊤ : X.Opens)) :
    ∃ t : NewtonBaseSection (h₁ k) (⊤ : X.Opens),
      ∀ a : Fin 29, expansion (h₁ k) a t = expansion (h₀ k) a s := by
  let c := expansion (h₀ k) 0 s
  have hs := (exists_globalCoefficientWithExpansion_iff (h₀ k) c).mp
    ⟨s, fun a => globalCoefficientExpansion_chart_independent (h₀ k) s a 0⟩
  have ht : ∀ u ∈ c.support, ∀ p, RayHeight.heightThreshold (h₁ k) p ≤ characterPairing u p := by
    simpa only [simplePoleHeight_cast,simplePole_globalCharacter_iff] using
      (show ∀ u ∈ c.support, ∀ i, ordinaryCoefficientBound (fourHeightIndex k) i ≤ u i from by
        simpa only [zeroPoleHeight_cast,zeroPole_globalCharacter_iff] using hs)
  obtain ⟨t,ht'⟩ := (exists_globalCoefficientWithExpansion_iff (h₁ k) c).mpr ht
  exact ⟨t,fun a => (ht' a).trans (globalCoefficientExpansion_chart_independent (h₀ k) s 0 a)⟩

theorem simplePoleNumerator_unique (k : Fin 5)
    (s t : NewtonBaseSection (h₁ k) (⊤ : X.Opens))
    (h : expansion (h₁ k) 0 s = expansion (h₁ k) 0 t) : s = t := by
  let N := simplePoleCoefficient k
  let J : TopCat.Sheaf AddCommGrpCat X := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  have hw : (⊤ : X.Opens) ≤ ⨆ a, W a := witnessNewtonMaximalOpens_cover.symm.le
  apply J.eq_of_locally_eq' W ⊤ (fun a => homOfLE (le_top : W a ≤ ⊤)) hw
  intro a
  apply RayHeight.toricCoefficientSectionExpansion_injective (h₁ k) (maximalFace a)
  exact (globalCoefficientExpansion_chart_independent (h₁ k) s a 0).trans
    (h.trans (globalCoefficientExpansion_chart_independent (h₁ k) t 0 a))

#print axioms exists_simplePoleSection_of_zeroPoleSection
#print axioms simplePoleNumerator_unique

end
end Mumford.Cubic.Toric
