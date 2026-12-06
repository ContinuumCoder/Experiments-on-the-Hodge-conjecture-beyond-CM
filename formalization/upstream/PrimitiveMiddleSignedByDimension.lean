import MumfordUpstream.MiddleBlockSorting
import MumfordUpstream.MiddleSlotRotation
import MumfordUpstream.EvenMiddleShuffle
import MumfordUpstream.PrimitiveNeutralIncidenceByDimension
import MumfordUpstream.MiddleDegreeSlotParity
import MumfordUpstream.KahlerCoframeIncidence

/-! The primitive middle wedge has a common phase on every pair of complementary blocks. -/

namespace Mumford.Betti.DegreeBounded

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

variable {n : ℕ}

private def slotRotationSign {n : ℕ} (i : Fin (n+n)) : ℝ :=
  if i.val % 2 = 1 then -1 else 1

private theorem pairedBasis_rotation (b : Module.Basis (Fin n) ℂ E) (i : Fin (n+n)) :
    Complex.I • pairedRealBasis b i =
      slotRotationSign (n := n) i • pairedRealBasis b (allPlaneFlip n i) := by
  have hb := pairedRealBasis_eq_pairedVectors b
  rcases slot_cases (n := n) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · have he : (even n j).val % 2 ≠ 1 := by
      rw [even, pairedIndex_val, Fin.val_zero, zero_add]
      omega
    rw [hb, allPlaneFlip_even, slotRotationSign, if_neg he, one_smul,
      pairedVectors_even, pairedVectors_odd]
  · have ho : (odd n j).val % 2 = 1 := by
      rw [odd, pairedIndex_val, Fin.val_one]
      omega
    rw [hb, allPlaneFlip_odd, slotRotationSign, if_pos ho,
      pairedVectors_even, pairedVectors_odd, smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul]

private theorem powSign_zsmul_eq (m : ℕ) (z : ℂ) :
    ((-1 : ℤˣ)^m) • z = (-1 : ℂ)^m * z := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  simp [smul_eq_mul]

private theorem orderSlotRotationProduct (s : Finset (Fin (n+n))) (hs : s.card = n) :
    (∏ j, slotRotationSign (n := n) (s.orderEmbOfFin hs j)) =
      (-1 : ℝ)^((s.filter fun i => i.val%2=1).card) := by
  conv_rhs =>
    rw [← Finset.prod_const, Finset.prod_filter,
      ← s.map_orderEmbOfFin_univ hs, Finset.prod_map]
  rfl

private theorem primitive_middle_ordered_rotation
    (b : Module.Basis (Fin n) ℂ E) (a : FormValue E n) (χ : ℂ)
    (hrot : ∀ v : Fin n → E, a (fun i => Complex.I • v i) = χ * a v)
    (hComplement : ∀ s : Finset (Fin (n+n)), s.card = n →
      exteriorCoefficient (pairedRealBasis b) a sᶜ =
        (-1 : ℂ)^(fullPlanes (n := n) s).card *
          exteriorCoefficient (pairedRealBasis b) a (rotatedSlots (n := n) s))
    (s : Finset (Fin (n+n))) (hs : s.card = n) :
    (-1 : ℂ)^((s.filter fun i => i.val%2=1).card) *
      exteriorCoefficient (pairedRealBasis b) a sᶜ =
      χ * exteriorCoefficient (pairedRealBasis b) a s := by
  let B := pairedRealBasis b
  let s' := rotatedSlots (n := n) s
  have hs' : s'.card = n := (rotatedSlots_card (n := n) s).trans hs
  let k := (fullPlanes (n := n) s).card
  let m := (s.filter fun i => i.val % 2 = 1).card
  let T := B ∘ s.orderEmbOfFin hs
  let U := B ∘ s'.orderEmbOfFin hs'
  obtain ⟨δ,hδ,h⟩ := orderedSlots_rotated_permutation (n := n) s hs
  have hv : (fun i => Complex.I • T i) =
      fun i => slotRotationSign (n := n) (s.orderEmbOfFin hs i) • (U ∘ δ) i := by
    funext i
    have hi := pairedBasis_rotation b (s.orderEmbOfFin hs i)
    change Complex.I • T i = _ at hi
    change _ = slotRotationSign (n := n) (s.orderEmbOfFin hs i) •
      B (s'.orderEmbOfFin hs' (δ i))
    rwa [h i] at hi
  have hcoeff : a (U ∘ δ) = δ.sign • a U := a.map_perm U δ
  have hphase : χ * a T = ((-1 : ℝ)^m) • (δ.sign • a U) := by
    rw [← hrot T, hv]
    have hsmul := a.toAlternatingMap.map_smul_univ
      (fun i => slotRotationSign (n := n) (s.orderEmbOfFin hs i)) (U ∘ δ)
    change a (fun i => slotRotationSign (n := n) (s.orderEmbOfFin hs i) • (U ∘ δ) i) =
      (∏ i, slotRotationSign (n := n) (s.orderEmbOfFin hs i)) • a (U ∘ δ) at hsmul
    rw [orderSlotRotationProduct s hs, hcoeff] at hsmul
    exact hsmul
  have hcomp := hComplement s hs
  rw [exteriorCoefficient_of_card B a s' hs'] at hcomp
  rw [exteriorCoefficient_of_card B a s hs, hcomp]
  change (-1 : ℂ)^m * ((-1 : ℂ)^k * a U) = χ * a T
  rw [hphase, hδ, powSign_zsmul_eq, Complex.real_smul]
  simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, k]

private theorem sorted_middle_blocks_of_finset (σ : Equiv.Perm (Fin (n+n)))
    (h₀ : StrictMono (leftBlock (n := n) σ)) (h₁ : StrictMono (rightBlock (n := n) σ)) :
    ∃ (s : Finset (Fin (n+n))) (hs : s.card = n) (hs' : sᶜ.card = n),
      leftBlock σ = s.orderEmbOfFin hs ∧ rightBlock σ = sᶜ.orderEmbOfFin hs' := by
  let s := Finset.univ.image (leftBlock (n := n) σ)
  have hs : s.card = n := by
    change (Finset.univ.image (leftBlock (n := n) σ)).card = n
    rw [Finset.card_image_of_injective _ h₀.injective, Finset.card_univ, Fintype.card_fin]
  have hs' : sᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hs]
    omega
  refine ⟨s,hs,hs',?_,?_⟩
  · exact Finset.orderEmbOfFin_unique hs
      (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) h₀
  · apply Finset.orderEmbOfFin_unique hs' _ h₁
    intro i
    rw [Finset.mem_compl]
    intro hi
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp hi
    have he : Fin.castAdd n j = Fin.natAdd n i := σ.injective h
    have hv := congrArg Fin.val he
    change j.val = n+i.val at hv
    omega

/-- The scalar rotation character determines every signed pair
in the normalized primitive middle wedge. -/
theorem primitive_middle_signed_blocks_of_complement (hEven : Even (∑ i : Fin n, i.val))
    (b : Module.Basis (Fin n) ℂ E)
    (a ac : FormValue E n) (χ : ℂ)
    (hComplement : ∀ s : Finset (Fin (n+n)), s.card = n →
      exteriorCoefficient (pairedRealBasis b) a sᶜ =
        (-1 : ℂ)^(fullPlanes (n := n) s).card *
          exteriorCoefficient (pairedRealBasis b) a (rotatedSlots (n := n) s))
    (hrot : ∀ v : Fin n → E, a (fun i => Complex.I • v i) = χ * a v)
    (hconj : ∀ v, ac v = star (a v)) :
    ∀ σ : Equiv.Perm (Fin (n+n)),
      σ.sign • ac (fun i => pairedRealBasis b (σ (Fin.natAdd n i))) =
        star χ * star (a (fun i => pairedRealBasis b (σ (Fin.castAdd n i)))) := by
  apply signedBlocks_of_increasingBlocks n a ac (pairedRealBasis b) (star χ)
  intro σ h₀ h₁
  obtain ⟨s,hs,hs',hl,hr⟩ := sorted_middle_blocks_of_finset σ h₀ h₁
  have h := primitive_middle_ordered_rotation b a χ hrot hComplement s hs
  have hsign := orderedMiddleShuffle_sign_of_even hEven s hs σ (congrFun hl) (congrFun hr)
  rw [selectedSlotSign] at hsign
  rw [hl, hr, hsign, powSign_zsmul_eq, hconj]
  rw [exteriorCoefficient_of_card _ _ _ hs, exteriorCoefficient_of_card _ _ _ hs'] at h
  have h' := congrArg star h
  simpa only [star_mul, star_pow, star_neg, star_one, mul_comm] using h'

#print axioms primitive_middle_signed_blocks_of_complement

end
end Mumford.Betti.DegreeBounded

namespace Mumford.Betti

open MumfordUpstream.MiddleDegreeShuffle
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic

noncomputable section

theorem primitive_middle_signed_blocks {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hn : n ≤ 5) (hEven : Even (∑ i : Fin n, i.val))
    (b : OrthonormalBasis (Fin n) ℂ E) (a ac : FormValue E n) (χ : ℂ)
    (hprim : covectorWedge (coframeKahlerForm b.toBasis) a = 0)
    (hrot : ∀ v : Fin n → E, a (fun i => Complex.I • v i) = χ * a v)
    (hconj : ∀ v, ac v = star (a v)) :
    ∀ σ : Equiv.Perm (Fin (n+n)),
      σ.sign • ac (fun i => pairedRealBasis b.toBasis (σ (Fin.natAdd n i))) =
        star χ * star (a (fun i => pairedRealBasis b.toBasis (σ (Fin.castAdd n i)))) :=
  DegreeBounded.primitive_middle_signed_blocks_of_complement hEven b.toBasis a ac χ
    (fun s hs => DegreeBounded.primitive_middle_rotated_complement (pairedRealBasis b.toBasis) a hn s hs
      (coframeKahlerWedge_incidence b a hprim)) hrot hconj

#print axioms primitive_middle_signed_blocks

end
end Mumford.Betti
