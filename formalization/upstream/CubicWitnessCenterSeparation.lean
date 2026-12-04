import MumfordUpstream.CubicWitnessGlobalCenterAffine

/-! The two affine centers have distinct reduced support. Localizing
at a parameter separating them recovers the corresponding local
ideal from their intersection. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 9800

theorem newtonOriginIdeal_eq_ker_eval :
    newtonOriginIdeal = RingHom.ker (eval (0 : Fin 5 → ℂ)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [RingHom.mem_ker]
  · intro P hp
    have h0 : P.coeff 0 = 0 := by
      change constantCoeff P = 0
      simpa [RingHom.mem_ker,eval_zero] using hp
    rw [← pow_one newtonOriginIdeal]
    apply (mem_pow_idealOfVars_iff' 1 P).mpr
    intro u hu
    have h : u.degree = 0 := Nat.lt_one_iff.mp hu
    rw [(Finsupp.degree_eq_zero_iff u).mp h]
    exact h0

theorem correctedOriginCenter_radical (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    (correctedOriginCenter D).radical = newtonOriginIdeal := by
  have hOrigin : newtonOriginIdeal.IsPrime := by
    rw [newtonOriginIdeal_eq_ker_eval]
    exact RingHom.ker_isPrime _
  have h := correctedOriginCenter_bounds D hD
  apply le_antisymm
  · simpa only [hOrigin.radical] using Ideal.radical_mono h.2
  · simpa only [Ideal.radical_pow newtonOriginIdeal (by decide : 90 ≠ 0),hOrigin.radical] using Ideal.radical_mono h.1

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)

theorem witnessAffineCenter_radical (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    (witnessAffineCenter h₀ h₁ hA hdet j D).radical =
      RingHom.ker (eval (actualFramedCenter (witnessRows ℂ) 8 j)) := by
  rw [witnessAffineCenter,← Ideal.comap_radical,correctedOriginCenter_radical D hD,newtonOriginIdeal_eq_ker_eval]
  ext P
  change eval 0 (witnessFramePolynomialEquiv h₀ h₁ hA hdet j P) = 0 ↔
    eval (actualFramedCenter (witnessRows ℂ) 8 j) P = 0
  rw [witnessFramePolynomialEquiv,eval_affineFramePolynomialEquiv,map_zero,add_zero]

theorem witnessAffineCenters_ne :
    actualFramedCenter (witnessRows ℂ) 8 0 0 ≠ actualFramedCenter (witnessRows ℂ) 8 1 0 := by
  have hRoot : framedSecondSectionRoot (witnessRows ℂ) 8 = -5 := by
    norm_num [framedSecondSectionRoot,coefficients,witnessRows,uCoefficients]
  norm_num [actualFramedCenter,hRoot,secondSectionCoordinates]

def oppositeCenterParameter (j : Fin 2) : NewtonAmbientRing :=
  X 0 - C (actualFramedCenter (witnessRows ℂ) 8 (1-j) 0)

theorem oppositeCenterParameter_eval_own (j : Fin 2) :
    eval (actualFramedCenter (witnessRows ℂ) 8 j) (oppositeCenterParameter j) ≠ 0 := by
  rw [oppositeCenterParameter,map_sub,eval_X,eval_C,sub_ne_zero]
  fin_cases j
  · exact witnessAffineCenters_ne
  · exact Ne.symm witnessAffineCenters_ne

theorem oppositeCenterParameter_mem_radical (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    oppositeCenterParameter j ∈ (witnessAffineCenter h₀ h₁ hA hdet (1-j) D).radical := by
  rw [witnessAffineCenter_radical h₀ h₁ hA hdet (1-j) D hD]
  simp [oppositeCenterParameter,RingHom.mem_ker]

def witnessAffineCenterUnion (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) : Ideal NewtonAmbientRing :=
  witnessAffineCenter h₀ h₁ hA hdet 0 (D 0) ⊓ witnessAffineCenter h₀ h₁ hA hdet 1 (D 1)

private theorem map_inf_eq_if_other_map_top {R S : Type*} [CommRing R] [CommRing S]
    (I J : Ideal R) (f : R →+* S) (h : J.map f = ⊤) :
    (I ⊓ J).map f = I.map f := by
  apply le_antisymm (Ideal.map_mono inf_le_left)
  have hM : I*J ≤ I ⊓ J := le_inf Ideal.mul_le_left Ideal.mul_le_right
  have hh := Ideal.map_mono (f := f) hM
  rwa [Ideal.map_mul,h,← Ideal.one_eq_top,mul_one] at hh

theorem witnessAffineCenterUnion_map (D : Fin 2 → Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ j i, (D j i).IsHomogeneous 2) (j : Fin 2)
    {S : Type*} [CommRing S] (f : NewtonAmbientRing →+* S)
    (hf : IsUnit (f (oppositeCenterParameter j))) :
    (witnessAffineCenterUnion h₀ h₁ hA hdet D).map f =
      (witnessAffineCenter h₀ h₁ hA hdet j (D j)).map f := by
  let J := witnessAffineCenter h₀ h₁ hA hdet (1-j) (D (1-j))
  have hJ : J.map f = ⊤ := by
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp
      (oppositeCenterParameter_mem_radical h₀ h₁ hA hdet j (D (1-j)) (hD (1-j)))
    have h := Ideal.mem_map_of_mem f hn
    rw [map_pow] at h
    exact Ideal.eq_top_of_isUnit_mem _ h (hf.pow n)
  have hUnion : witnessAffineCenterUnion h₀ h₁ hA hdet D =
      witnessAffineCenter h₀ h₁ hA hdet j (D j) ⊓ J := by
    fin_cases j
    · rfl
    · change witnessAffineCenter h₀ h₁ hA hdet 0 (D 0) ⊓ witnessAffineCenter h₀ h₁ hA hdet 1 (D 1) =
        witnessAffineCenter h₀ h₁ hA hdet 1 (D 1) ⊓ witnessAffineCenter h₀ h₁ hA hdet 0 (D 0)
      exact inf_comm (witnessAffineCenter h₀ h₁ hA hdet 0 (D 0)) (witnessAffineCenter h₀ h₁ hA hdet 1 (D 1))
  rw [hUnion,map_inf_eq_if_other_map_top _ _ _ hJ]

#print axioms witnessAffineCenter_radical
#print axioms witnessAffineCenterUnion_map

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
