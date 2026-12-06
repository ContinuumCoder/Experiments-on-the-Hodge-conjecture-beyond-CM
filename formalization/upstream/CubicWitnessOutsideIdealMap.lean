import MumfordUpstream.CubicWitnessStrictPoleToOriginal
import MumfordUpstream.CubicWitnessStrictOutside
import MumfordUpstream.SchemeImageRegularPrincipal

/-! On affines away from the two blowup centres, the strict Cartier
ideal is the image of the original cubic Cartier ideal. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

theorem affineIdeal_eq_of_comap_open_eq {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
    (I J : X.IdealSheafData) (e : I.comap j = J.comap j)
    (V : X.affineOpens) (hV : V.1 ≤ j.opensRange) : I.ideal V = J.ideal V := by
  let W := j ⁻¹ᵁ V.1
  have hW : j ''ᵁ W = V.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hV]
  let E : W.toScheme ≅ V.1.toScheme := j.isoImage W ≪≫ X.isoOfEq hW
  let : IsAffine V.1.toScheme := V.2
  let V₀ : Y.affineOpens := ⟨W,IsAffine.of_isIso E.hom⟩
  let U : X.affineOpens := ⟨j ''ᵁ W,V₀.2.image_of_isOpenImmersion j⟩
  let hWU : V₀.1 ≤ j ⁻¹ᵁ U.1 := fun x hx => ⟨x,hx,rfl⟩
  have h₀ : I.ideal U = J.ideal U := by
    have h := congrArg (fun K : Y.IdealSheafData => K.ideal V₀) e
    rw [pullbackIdeal_preimage_affine I j U V₀ hWU, pullbackIdeal_preimage_affine J j U V₀ hWU] at h
    have hj : j.appLE U.1 V₀.1 hWU = (j.appIso W).hom := by
      rw [Scheme.Hom.appIso_hom']
    rw [hj] at h
    let e := (j.appIso W).commRingCatIsoToRingEquiv
    have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext e.symm_apply_apply
    have hh := congrArg (Ideal.map e.symm.toRingHom) h
    change Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom (I.ideal U)) =
      Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom (J.ideal U)) at hh
    rwa [Ideal.map_map, Ideal.map_map, hc, Ideal.map_id, Ideal.map_id] at hh
  exact (congrArg (fun U => I.ideal U = J.ideal U) (Subtype.ext hW)).mp h₀

#print axioms affineIdeal_eq_of_comap_open_eq

end
end MumfordUpstream

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD

theorem witnessStrictIdeal_affine_kernel_outside
    (U : cubicAmbientScheme.affineOpens) (V : (M h₀ h₁ hA hdet D hD).globalModel.affineOpens)
    (hVU : V.1 ≤ (M h₀ h₁ hA hdet D hD).toBase ⁻¹ᵁ U.1)
    (hV : V.1 ≤ (M h₀ h₁ hA hdet D hD).toBase ⁻¹ᵁ witnessModelOutside) :
    RingHom.ker ((J h₀ h₁ hA hdet D hD).ker.subschemeι.app V.1).hom =
      (RingHom.ker (C.app U.1).hom).map ((M h₀ h₁ hA hdet D hD).toBase.appLE U.1 V.1 hVU).hom := by
  let m := M h₀ h₁ hA hdet D hD
  let j := J h₀ h₁ hA hdet D hD
  let : IsClosedImmersion j := inferInstanceAs
    (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  obtain ⟨_,H⟩ := witnessStrictOutside_isPullback h₀ h₁ hA hdet D hD
  let p := pullback.fst m.outside.ι C
  have h₁' : j.ker.comap m.outsideInclusion = p.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j m.outsideInclusion,
      ← H.flip.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso]
  have hC' : C.ker.comap m.outside.ι = p.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion C m.outside.ι]
  have hI : j.ker.comap m.outsideInclusion = (C.ker.comap m.toBase).comap m.outsideInclusion := by
    rw [← Scheme.IdealSheafData.comap_comp, m.modelInclusion_toBase true]
    exact h₁'.trans hC'.symm
  have hV' : V.1 ≤ m.outsideInclusion.opensRange := by
    rw [← m.outsideInclusion_preimage,m.outside.opensRange_ι]
    exact hV
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, ← Scheme.Hom.ker_apply C]
  exact (affineIdeal_eq_of_comap_open_eq m.outsideInclusion _ _ hI V hV').trans
    (pullbackIdeal_preimage_affine C.ker m.toBase U V hVU)

#print axioms witnessStrictIdeal_affine_kernel_outside

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
