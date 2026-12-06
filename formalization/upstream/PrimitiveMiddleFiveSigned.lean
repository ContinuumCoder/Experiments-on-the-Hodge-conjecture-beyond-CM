import MumfordUpstream.MiddleBlockSorting
import MumfordUpstream.MiddleSlotRotation
import MumfordUpstream.MiddleDegreeShuffle
import MumfordUpstream.MiddleDegreeSlotParity
import MumfordUpstream.KahlerCoframeIncidence

/-! The primitive middle wedge has a common phase on every pair of complementary blocks. -/

namespace Mumford.Betti

open MumfordUpstream.MiddleDegreeShuffle
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5200
set_option maxHeartbeats 3800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private def slotRotationSign {n : ℕ} (i : Fin (n+n)) : ℝ :=
  if i.val % 2 = 1 then -1 else 1

private theorem pairedBasis_rotation (b : Module.Basis (Fin 5) ℂ E) (i : Fin 10) :
    Complex.I • pairedRealBasis b i =
      slotRotationSign (n := 5) i • pairedRealBasis b (allPlaneFlip 5 i) := by
  have hb := pairedRealBasis_eq_pairedVectors b
  rcases slot_cases (n := 5) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · have he : (even 5 j).val % 2 ≠ 1 := by
      rw [even, pairedIndex_val, Fin.val_zero, zero_add]
      omega
    rw [hb, allPlaneFlip_even, slotRotationSign, if_neg he, one_smul,
      pairedVectors_even, pairedVectors_odd]
  · have ho : (odd 5 j).val % 2 = 1 := by
      rw [odd, pairedIndex_val, Fin.val_one]
      omega
    rw [hb, allPlaneFlip_odd, slotRotationSign, if_pos ho,
      pairedVectors_even, pairedVectors_odd, smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul]

private theorem powSign_zsmul_eq (m : ℕ) (z : ℂ) :
    ((-1 : ℤˣ)^m) • z = (-1 : ℂ)^m * z := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  simp [smul_eq_mul]

private theorem orderSlotRotationProduct (s : Finset (Fin 10)) (hs : s.card = 5) :
    (∏ j, slotRotationSign (n := 5) (s.orderEmbOfFin hs j)) =
      (-1 : ℝ)^((s.filter fun i => i.val%2=1).card) := by
  conv_rhs =>
    rw [← Finset.prod_const, Finset.prod_filter,
      ← s.map_orderEmbOfFin_univ hs, Finset.prod_map]
  rfl

private theorem primitive_middle_ordered_rotation
    (b : Module.Basis (Fin 5) ℂ E) (a : FormValue E 5) (χ : ℂ)
    (hrot : ∀ v : Fin 5 → E, a (fun i => Complex.I • v i) = χ * a v)
    (hComplement : ∀ s : Finset (Fin 10), s.card = 5 →
      exteriorCoefficient (pairedRealBasis b) a sᶜ =
        (-1 : ℂ)^(fullPlanes (n := 5) s).card *
          exteriorCoefficient (pairedRealBasis b) a (rotatedSlots (n := 5) s))
    (s : Finset (Fin 10)) (hs : s.card = 5) :
    (-1 : ℂ)^((s.filter fun i => i.val%2=1).card) *
      exteriorCoefficient (pairedRealBasis b) a sᶜ =
      χ * exteriorCoefficient (pairedRealBasis b) a s := by
  let B := pairedRealBasis b
  let s' := rotatedSlots (n := 5) s
  have hs' : s'.card = 5 := (rotatedSlots_card (n := 5) s).trans hs
  let k := (fullPlanes (n := 5) s).card
  let m := (s.filter fun i => i.val % 2 = 1).card
  let T := B ∘ s.orderEmbOfFin hs
  let U := B ∘ s'.orderEmbOfFin hs'
  obtain ⟨δ,hδ,h⟩ := orderedSlots_rotated_permutation (n := 5) s hs
  have hv : (fun i => Complex.I • T i) =
      fun i => slotRotationSign (n := 5) (s.orderEmbOfFin hs i) • (U ∘ δ) i := by
    funext i
    have hi := pairedBasis_rotation b (s.orderEmbOfFin hs i)
    change Complex.I • T i = _ at hi
    change _ = slotRotationSign (n := 5) (s.orderEmbOfFin hs i) •
      B (s'.orderEmbOfFin hs' (δ i))
    rwa [h i] at hi
  have hcoeff : a (U ∘ δ) = δ.sign • a U := a.map_perm U δ
  have hphase : χ * a T = ((-1 : ℝ)^m) • (δ.sign • a U) := by
    rw [← hrot T, hv]
    have hsmul := a.toAlternatingMap.map_smul_univ
      (fun i => slotRotationSign (n := 5) (s.orderEmbOfFin hs i)) (U ∘ δ)
    change a (fun i => slotRotationSign (n := 5) (s.orderEmbOfFin hs i) • (U ∘ δ) i) =
      (∏ i, slotRotationSign (n := 5) (s.orderEmbOfFin hs i)) • a (U ∘ δ) at hsmul
    rw [orderSlotRotationProduct s hs, hcoeff] at hsmul
    exact hsmul
  have hcomp := hComplement s hs
  rw [exteriorCoefficient_of_card B a s' hs'] at hcomp
  rw [exteriorCoefficient_of_card B a s hs, hcomp]
  change (-1 : ℂ)^m * ((-1 : ℂ)^k * a U) = χ * a T
  rw [hphase, hδ, powSign_zsmul_eq, Complex.real_smul]
  simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, k]

private theorem sorted_middle_blocks_of_finset (σ : Equiv.Perm (Fin 10))
    (h₀ : StrictMono (leftBlock (n := 5) σ)) (h₁ : StrictMono (rightBlock (n := 5) σ)) :
    ∃ (s : Finset (Fin 10)) (hs : s.card = 5) (hs' : sᶜ.card = 5),
      leftBlock σ = s.orderEmbOfFin hs ∧ rightBlock σ = sᶜ.orderEmbOfFin hs' := by
  let s := Finset.univ.image (leftBlock (n := 5) σ)
  have hs : s.card = 5 := by
    change (Finset.univ.image (leftBlock (n := 5) σ)).card = 5
    rw [Finset.card_image_of_injective _ h₀.injective, Finset.card_univ, Fintype.card_fin]
  have hs' : sᶜ.card = 5 := by rw [Finset.card_compl, Fintype.card_fin, hs]
  refine ⟨s,hs,hs',?_,?_⟩
  · exact Finset.orderEmbOfFin_unique hs
      (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) h₀
  · apply Finset.orderEmbOfFin_unique hs' _ h₁
    intro i
    rw [Finset.mem_compl]
    intro hi
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp hi
    have he : Fin.castAdd 5 j = Fin.natAdd 5 i := σ.injective h
    have hv := congrArg Fin.val he
    change j.val = 5+i.val at hv
    omega

/-- The scalar rotation character determines every signed pair
in the normalized primitive middle wedge. -/
theorem primitive_middle_five_signed_blocks_of_complement (b : Module.Basis (Fin 5) ℂ E)
    (a ac : FormValue E 5) (χ : ℂ)
    (hComplement : ∀ s : Finset (Fin 10), s.card = 5 →
      exteriorCoefficient (pairedRealBasis b) a sᶜ =
        (-1 : ℂ)^(fullPlanes (n := 5) s).card *
          exteriorCoefficient (pairedRealBasis b) a (rotatedSlots (n := 5) s))
    (hrot : ∀ v : Fin 5 → E, a (fun i => Complex.I • v i) = χ * a v)
    (hconj : ∀ v, ac v = star (a v)) :
    ∀ σ : Equiv.Perm (Fin 10),
      σ.sign • ac (fun i => pairedRealBasis b (σ (Fin.natAdd 5 i))) =
        star χ * star (a (fun i => pairedRealBasis b (σ (Fin.castAdd 5 i)))) := by
  apply signedBlocks_of_increasingBlocks 5 a ac (pairedRealBasis b) (star χ)
  intro σ h₀ h₁
  obtain ⟨s,hs,hs',hl,hr⟩ := sorted_middle_blocks_of_finset σ h₀ h₁
  have h := primitive_middle_ordered_rotation b a χ hrot hComplement s hs
  have hsign := orderedMiddleShuffle_sign s hs σ (congrFun hl) (congrFun hr)
  rw [selectedSlotSign] at hsign
  rw [hl, hr, hsign, powSign_zsmul_eq, hconj]
  rw [exteriorCoefficient_of_card _ _ _ hs, exteriorCoefficient_of_card _ _ _ hs'] at h
  have h' := congrArg star h
  simpa only [star_mul, star_pow, star_neg, star_one, mul_comm] using h'

#print axioms primitive_middle_five_signed_blocks_of_complement

end
end Mumford.Betti
