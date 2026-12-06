import MumfordUpstream.MiddleSlotRotation
import MumfordUpstream.KahlerPairedSymbols
import MumfordUpstream.SmallPrimitiveComplement

/-! Complementation within the neutral planes of a primitive middle coefficient. -/

namespace Mumford.Betti.DegreeBounded

open MumfordUpstream.MiddleDegreeShuffle
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open MumfordUpstream.FourfoldPrimitiveCoefficients
open OAI.Analysis.DifferentialForms.Manifold.Basic
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3800
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}
variable (B : Module.Basis (Fin (n+n)) ℝ E) (a : FormValue E n)

private abbrev neutral (s : Finset (Fin (n+n))) := fullPlanes (n := n) s ∪ emptyPlanes s
private abbrev planeEmbedding (s : Finset (Fin (n+n))) : (↥(neutral s)) ↪ Fin n :=
  ⟨Subtype.val, Subtype.val_injective⟩

def fillNeutral (s : Finset (Fin (n+n))) (t : Finset (↥(neutral s))) : Finset (Fin (n+n)) :=
  singleSlots (n := n) s ∪ planePairs (t.map (planeEmbedding s))

private theorem fullSubsetNeutral (s : Finset (Fin (n+n))) :
    fullPlanes (n := n) s ⊆ neutral s := Finset.subset_union_left

private def fullNeutral (s : Finset (Fin (n+n))) : Finset (↥(neutral s)) :=
  Finset.univ.filter fun i => i.val ∈ fullPlanes (n := n) s

private theorem fullNeutral_map (s : Finset (Fin (n+n))) :
    (fullNeutral s).map (planeEmbedding s) = fullPlanes (n := n) s := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hj
    have h := (Finset.mem_filter.mp hi).2
    change i.val = j at he
    exact he ▸ h
  · intro hj
    refine Finset.mem_map.mpr ⟨⟨j,fullSubsetNeutral s hj⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩

private theorem map_planeEmbedding_subset (s : Finset (Fin (n+n)))
    (t : Finset (↥(neutral s))) : t.map (planeEmbedding s) ⊆ neutral s := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  exact i.property

private theorem fillNeutral_card (s : Finset (Fin (n+n))) (hs : s.card = n)
    (t : Finset (↥(neutral s))) :
    (fillNeutral s t).card + 2*(fullPlanes (n := n) s).card = n + 2*t.card := by
  have h := congrArg Finset.card (slots_union (n := n) s)
  rw [Finset.card_union_of_disjoint
    (disjoint_singleSlots_pairs (n := n) s (fullPlanes (n := n) s) Finset.subset_union_left), planePairs_card, hs] at h
  have hd : Disjoint (singleSlots (n := n) s) (planePairs (t.map (planeEmbedding s))) :=
    disjoint_singleSlots_pairs (n := n) s _ (map_planeEmbedding_subset s t)
  rw [fillNeutral, Finset.card_union_of_disjoint hd, planePairs_card, Finset.card_map]
  omega

private theorem fillNeutral_full (s : Finset (Fin (n+n))) (t : Finset (↥(neutral s))) :
    fullPlanes (n := n) (fillNeutral s t) = t.map (planeEmbedding s) := by
  ext i
  simp only [fullPlanes, Finset.mem_filter, Finset.mem_univ, true_and, fillNeutral,
    Finset.mem_union, even_mem_planePairs, odd_mem_planePairs, singleSlots, allPlaneFlip_even,
    allPlaneFlip_odd]
  tauto

private theorem fillNeutral_erasePair (s : Finset (Fin (n+n))) (t : Finset (↥(neutral s)))
    (i : ↥(neutral s)) (hi : i ∈ t) :
    ((fillNeutral s t).erase (even n i.val)).erase (odd n i.val) =
      fillNeutral s (t.erase i) := by
  have hd := disjoint_singleSlots_pairs s (t.map (planeEmbedding s)) (map_planeEmbedding_subset s t)
  have he : even n i.val ∉ singleSlots s := fun he =>
    (Finset.disjoint_left.mp hd he) (even_mem_planePairs.mpr (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  have ho : odd n i.val ∉ singleSlots s := fun ho =>
    (Finset.disjoint_left.mp hd ho) (odd_mem_planePairs.mpr (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  have hcut : ((planePairs (t.map (planeEmbedding s))).erase (even n i.val)).erase (odd n i.val) =
      planePairs ((t.erase i).map (planeEmbedding s)) := by
    ext j
    rw [Finset.map_erase]
    rcases slot_cases (n := n) j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have hne : even n j ≠ odd n i.val := fun h =>
        (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst ((pairedIndex n).injective h))
      simp only [Finset.mem_erase, even_mem_planePairs, planeEmbedding, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_,he,m⟩
        exact ⟨fun h => he (congrArg (even n) h),m⟩
      · rintro ⟨he,m⟩
        exact ⟨hne,fun h => he (congrArg Prod.snd ((pairedIndex n).injective h)),m⟩
    · have hne : odd n j ≠ even n i.val := fun h =>
        (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst ((pairedIndex n).injective h))
      simp only [Finset.mem_erase, odd_mem_planePairs, planeEmbedding, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨he,_,m⟩
        exact ⟨fun h => he (congrArg (odd n) h),m⟩
      · rintro ⟨he,m⟩
        exact ⟨fun h => he (congrArg Prod.snd ((pairedIndex n).injective h)),hne,m⟩
  rw [fillNeutral, Finset.erase_union_distrib, Finset.erase_union_distrib,
    Finset.erase_eq_of_notMem he, Finset.erase_eq_of_notMem ho, hcut]
  rfl

/-- Once the coefficient of one Kähler wedge is read off at the
rows two degrees above the middle, the coefficient on the complementary
neutral occupancy differs by the primitive sign. -/
theorem primitive_middle_neutral_complement (hn : n ≤ 5) (s : Finset (Fin (n+n))) (hs : s.card = n)
    (hIncidence : ∀ u : Finset (Fin (n+n)), u.card = n+2 →
      ∑ i ∈ fullPlanes (n := n) u,
        exteriorCoefficient B a ((u.erase (even n i)).erase (odd n i)) = 0) :
    exteriorCoefficient B a (fillNeutral s (fullNeutral s)ᶜ) =
      (-1 : ℂ)^(fullPlanes (n := n) s).card * exteriorCoefficient B a s := by
  let k := (fullPlanes (n := n) s).card
  have hc : Fintype.card (↥(neutral s)) = 2*k := by
    rw [Fintype.card_coe]
    exact neutralPlanes_card (n := n) s hs
  have hfull : (fullNeutral s).card = k := by
    have he := congrArg Finset.card (fullNeutral_map s)
    rwa [Finset.card_map] at he
  have hsrc : fillNeutral s (fullNeutral s) = s := by rw [fillNeutral, fullNeutral_map, slots_union]
  have hrows (t : Finset (↥(neutral s))) (ht : t.card = k+1) :
      ∑ i ∈ t, exteriorCoefficient B a (fillNeutral s (t.erase i)) = 0 := by
    have hu : (fillNeutral s t).card = n+2 := by
      have h := fillNeutral_card s hs t
      change (fillNeutral s t).card + 2*k = n+2*t.card at h
      omega
    have h := hIncidence (fillNeutral s t) hu
    rw [fillNeutral_full, Finset.sum_map] at h
    change (∑ i ∈ t, exteriorCoefficient B a
      (((fillNeutral s t).erase (even n i.val)).erase (odd n i.val))) = 0 at h
    calc
      _ = ∑ i ∈ t, exteriorCoefficient B a
          (((fillNeutral s t).erase (even n i.val)).erase (odd n i.val)) :=
        Finset.sum_congr rfl (fun i hi => congrArg (exteriorCoefficient B a)
          ((fillNeutral_erasePair s t i hi).symm))
      _ = 0 := h
  have hSmall : k ≤ 2 := by
    have hd := disjoint_singleSlots_pairs (n := n) s (fullPlanes (n := n) s) Finset.subset_union_left
    have h := congrArg Finset.card (slots_union (n := n) s)
    rw [Finset.card_union_of_disjoint hd, planePairs_card, hs] at h
    change (singleSlots (n := n) s).card + 2*k = n at h
    omega
  have he := primitiveMiddle_smallComplement k hSmall hc
    (fun t => exteriorCoefficient B a (fillNeutral s t)) hrows (fullNeutral s) hfull
  change exteriorCoefficient B a (fillNeutral s (fullNeutral s)ᶜ) =
    (-1 : ℂ)^k * exteriorCoefficient B a (fillNeutral s (fullNeutral s)) at he
  rwa [hsrc] at he

#print axioms primitive_middle_neutral_complement

private theorem neutralComplement_map (s : Finset (Fin (n+n))) :
    ((fullNeutral s)ᶜ).map (planeEmbedding s) = emptyPlanes (n := n) s := by
  have hmem (i : ↥(neutral s)) : i ∈ fullNeutral s ↔ i.val ∈ fullPlanes (n := n) s := by
    rw [← fullNeutral_map s]
    constructor
    · intro hi
      exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
    · intro hi
      obtain ⟨j,hj,h⟩ := Finset.mem_map.mp hi
      have he : j = i := Subtype.ext h
      exact he ▸ hj
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    have h := Finset.mem_union.mp i.property
    exact h.resolve_left (fun hf => (Finset.mem_compl.mp hi) ((hmem i).mpr hf))
  · intro hj
    let i : ↥(neutral s) := ⟨j, Finset.mem_union_right _ hj⟩
    refine Finset.mem_map.mpr ⟨i,Finset.mem_compl.mpr ?_,rfl⟩
    intro hi
    have hf := (hmem i).mp hi
    simp only [fullPlanes, emptyPlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hf hj
    exact hj.1 hf.1

theorem fillNeutral_rotatedComplement (s : Finset (Fin (n+n))) :
    fillNeutral (rotatedSlots (n := n) s) (fullNeutral (rotatedSlots (n := n) s))ᶜ = sᶜ := by
  rw [fillNeutral, neutralComplement_map, singleSlots_rotatedSlots_eq_compl,
    emptyPlanes_rotatedSlots, ← fullPlanes_compl, slots_union]

/-- The complement coefficient of a middle-degree set is the coefficient
of its rotated set, up to the primitive incidence sign. -/
theorem primitive_middle_rotated_complement (hn : n ≤ 5) (s : Finset (Fin (n+n))) (hs : s.card = n)
    (hIncidence : ∀ u : Finset (Fin (n+n)), u.card = n+2 →
      ∑ i ∈ fullPlanes (n := n) u,
        exteriorCoefficient B a ((u.erase (even n i)).erase (odd n i)) = 0) :
    exteriorCoefficient B a sᶜ =
      (-1 : ℂ)^(fullPlanes (n := n) s).card * exteriorCoefficient B a (rotatedSlots (n := n) s) := by
  have h := primitive_middle_neutral_complement B a hn (rotatedSlots (n := n) s)
    ((rotatedSlots_card (n := n) s).trans hs) hIncidence
  rwa [fillNeutral_rotatedComplement, fullPlanes_rotatedSlots] at h

#print axioms primitive_middle_rotated_complement

end
end Mumford.Betti.DegreeBounded
