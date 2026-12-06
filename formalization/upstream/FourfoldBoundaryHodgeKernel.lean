import MumfordUpstream.FourfoldOpenBoundaryCover
import MumfordUpstream.ThreefoldGysinHodgeType
import MumfordUpstream.ProjectiveBettiPure

/-! Degree-four restriction from a projective fourfold to a nonempty
open has a Hodge-stable kernel, using degree-five boundary localization. -/

namespace Mumford.Coniveau

open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open Mumford.Betti MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open scoped TensorProduct

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200
set_option maxHeartbeats 3800000

private theorem projectiveMap_isProper {X Y : Variety} (f : X.toOver ⟶ Y.toOver) : IsProper f.left := by
  have h : IsProper (f.left ≫ Y.structureMap) :=
    f.w.symm ▸ X.presentation.isProper
  exact @IsProper.of_comp _ _ _ f.left Y.structureMap h Y.presentation.isProper.toIsSeparated

theorem degreeTwo_threefold_Gysin_maps_projectiveBettiPure_piece {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (hX : X.complexDimension = 3) (hY : Y.complexDimension = 4)
    (p q : ℕ) :
    ((projectiveBettiPure X 2 (by decide)).piece p q).map
      ((pushforward f 2 4 4 (by rw [hX]) (by rw [hY])).baseChange ℂ) ≤
        (projectiveBettiPure Y 4 (by decide)).piece (p+1) (q+1) := by
  by_cases h : p+q = 2
  · rintro _ ⟨a,ha,rfl⟩
    let i : Bidegree 2 := ⟨(p,q),h⟩
    have hType := (projectiveBettiPure_piece (X := X) (by decide) h a).mp ha
    have hImage := degreeTwo_threefold_Gysin_mem_hodgePiece f (projectiveMap_isProper f) hX hY
      i (bettiComplexificationEquiv X 2 a) hType
    apply (projectiveBettiPure_piece (X := Y) (by decide) (show (p+1)+(q+1) = 4 from by omega) _).mpr
    have eq :
        scalarExtendedPushforward f 2 4 4 (by rw [hX]) (by rw [hY])
          (bettiComplexificationEquiv X 2 a) =
          bettiComplexificationEquiv Y 4 ((pushforward f 2 4 4 (by rw [hX]) (by rw [hY])).baseChange ℂ a) := by
      unfold scalarExtendedPushforward
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rw [← eq]
    exact hImage
  · rw [(projectiveBettiPure X 2 (by decide)).piece_eq_bot_of_add_ne p q h,Submodule.map_bot]
    exact bot_le

theorem fourfold_openRestriction_stableHodgeKernel (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (X : Variety) (hX : X.complexDimension = 4) {U : Over ProjectiveSpace.complexBase}
    (j : U ⟶ X.toOver) [Nonempty U.left] [IsOpenImmersion j.left] :
    ∀ i : ℕ × ℕ, ∀ z : ℂ ⊗[ℚ] X.rationalCohomology 4,
      ((schemeBettiMap (ModuleCat.of ℚ ℚ) 4 j).hom.baseChange ℂ) z = 0 →
      ((schemeBettiMap (ModuleCat.of ℚ ℚ) 4 j).hom.baseChange ℂ)
        (pureProjector (projectiveBettiPure X 4 (by decide)) i z) = 0 := by
  obtain ⟨k,E,g,hE,h⟩ := fourfold_openRestriction_kernel_eq_threefold_Gysin j localization hX
  exact stableKernel_of_ker_eq_iSup_typed_maps (projectiveBettiPure X 4 (by decide))
    (fun _ : Fin k => 2) (fun a => projectiveBettiPure (E a) 2 (by decide))
    (fun _ i => (i.1+1,i.2+1)) (schemeBettiMap (ModuleCat.of ℚ ℚ) 4 j).hom
    (fun a => pushforward (g a) 2 4 4 (by rw [hE a]) (by rw [hX])) h
    (fun a i => degreeTwo_threefold_Gysin_maps_projectiveBettiPure_piece (g a) (hE a) hX i.1 i.2)

#print axioms degreeTwo_threefold_Gysin_maps_projectiveBettiPure_piece
#print axioms fourfold_openRestriction_stableHodgeKernel

end
end Mumford.Coniveau
