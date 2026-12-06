import MumfordUpstream.MiddleSlotRotation
import MumfordUpstream.KahlerPairedSymbols
import MumfordUpstream.SmallPrimitiveComplement

/-! Complementation within the neutral planes of a primitive middle coefficient. -/

namespace Mumford.Betti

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
variable (B : Module.Basis (Fin 10) ℝ E) (a : FormValue E 5)

private abbrev neutral (s : Finset (Fin 10)) := fullPlanes (n := 5) s ∪ emptyPlanes s
private abbrev planeEmbedding (s : Finset (Fin 10)) : (↥(neutral s)) ↪ Fin 5 :=
  ⟨Subtype.val, Subtype.val_injective⟩

def fillNeutral (s : Finset (Fin 10)) (t : Finset (↥(neutral s))) : Finset (Fin 10) :=
  singleSlots (n := 5) s ∪ planePairs (t.map (planeEmbedding s))

private theorem fullSubsetNeutral (s : Finset (Fin 10)) :
    fullPlanes (n := 5) s ⊆ neutral s := Finset.subset_union_left

private def fullNeutral (s : Finset (Fin 10)) : Finset (↥(neutral s)) :=
  Finset.univ.filter fun i => i.val ∈ fullPlanes (n := 5) s

private theorem fullNeutral_map (s : Finset (Fin 10)) :
    (fullNeutral s).map (planeEmbedding s) = fullPlanes (n := 5) s := by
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

private theorem map_planeEmbedding_subset (s : Finset (Fin 10))
    (t : Finset (↥(neutral s))) : t.map (planeEmbedding s) ⊆ neutral s := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  exact i.property

private theorem fillNeutral_card (s : Finset (Fin 10)) (hs : s.card = 5)
    (t : Finset (↥(neutral s))) :
    (fillNeutral s t).card + 2*(fullPlanes (n := 5) s).card = 5 + 2*t.card := by
  have h := congrArg Finset.card (slots_union (n := 5) s)
  rw [Finset.card_union_of_disjoint
    (disjoint_singleSlots_pairs (n := 5) s (fullPlanes (n := 5) s) Finset.subset_union_left), planePairs_card, hs] at h
  have hd : Disjoint (singleSlots (n := 5) s) (planePairs (t.map (planeEmbedding s))) :=
    disjoint_singleSlots_pairs (n := 5) s _ (map_planeEmbedding_subset s t)
  rw [fillNeutral, Finset.card_union_of_disjoint hd, planePairs_card, Finset.card_map]
  omega

private theorem fillNeutral_full (s : Finset (Fin 10)) (t : Finset (↥(neutral s))) :
    fullPlanes (n := 5) (fillNeutral s t) = t.map (planeEmbedding s) := by
  ext i
  simp only [fullPlanes, Finset.mem_filter, Finset.mem_univ, true_and, fillNeutral,
    Finset.mem_union, even_mem_planePairs, odd_mem_planePairs, singleSlots, allPlaneFlip_even,
    allPlaneFlip_odd]
  tauto

private theorem fillNeutral_erasePair (s : Finset (Fin 10)) (t : Finset (↥(neutral s)))
    (i : ↥(neutral s)) (hi : i ∈ t) :
    ((fillNeutral s t).erase (even 5 i.val)).erase (odd 5 i.val) =
      fillNeutral s (t.erase i) := by
  have hd := disjoint_singleSlots_pairs s (t.map (planeEmbedding s)) (map_planeEmbedding_subset s t)
  have he : even 5 i.val ∉ singleSlots s := fun he =>
    (Finset.disjoint_left.mp hd he) (even_mem_planePairs.mpr (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  have ho : odd 5 i.val ∉ singleSlots s := fun ho =>
    (Finset.disjoint_left.mp hd ho) (odd_mem_planePairs.mpr (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  have hcut : ((planePairs (t.map (planeEmbedding s))).erase (even 5 i.val)).erase (odd 5 i.val) =
      planePairs ((t.erase i).map (planeEmbedding s)) := by
    ext j
    rw [Finset.map_erase]
    rcases slot_cases (n := 5) j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have hne : even 5 j ≠ odd 5 i.val := fun h =>
        (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst ((pairedIndex 5).injective h))
      simp only [Finset.mem_erase, even_mem_planePairs, planeEmbedding, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_,he,m⟩
        exact ⟨fun h => he (congrArg (even 5) h),m⟩
      · rintro ⟨he,m⟩
        exact ⟨hne,fun h => he (congrArg Prod.snd ((pairedIndex 5).injective h)),m⟩
    · have hne : odd 5 j ≠ even 5 i.val := fun h =>
        (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst ((pairedIndex 5).injective h))
      simp only [Finset.mem_erase, odd_mem_planePairs, planeEmbedding, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨he,_,m⟩
        exact ⟨fun h => he (congrArg (odd 5) h),m⟩
      · rintro ⟨he,m⟩
        exact ⟨fun h => he (congrArg Prod.snd ((pairedIndex 5).injective h)),hne,m⟩
  rw [fillNeutral, Finset.erase_union_distrib, Finset.erase_union_distrib,
    Finset.erase_eq_of_notMem he, Finset.erase_eq_of_notMem ho, hcut]
  rfl

/-- Once the coefficient of one Kähler wedge is read off at the
seven-slot rows, the five-slot coefficient on the complementary
neutral occupancy differs by the primitive sign. -/
theorem primitive_middle_neutral_complement (s : Finset (Fin 10)) (hs : s.card = 5)
    (hIncidence : ∀ u : Finset (Fin 10), u.card = 7 →
      ∑ i ∈ fullPlanes (n := 5) u,
        exteriorCoefficient B a ((u.erase (even 5 i)).erase (odd 5 i)) = 0) :
    exteriorCoefficient B a (fillNeutral s (fullNeutral s)ᶜ) =
      (-1 : ℂ)^(fullPlanes (n := 5) s).card * exteriorCoefficient B a s := by
  let k := (fullPlanes (n := 5) s).card
  have hc : Fintype.card (↥(neutral s)) = 2*k := by
    rw [Fintype.card_coe]
    exact neutralPlanes_card (n := 5) s hs
  have hfull : (fullNeutral s).card = k := by
    have he := congrArg Finset.card (fullNeutral_map s)
    rwa [Finset.card_map] at he
  have hsrc : fillNeutral s (fullNeutral s) = s := by rw [fillNeutral, fullNeutral_map, slots_union]
  have hrows (t : Finset (↥(neutral s))) (ht : t.card = k+1) :
      ∑ i ∈ t, exteriorCoefficient B a (fillNeutral s (t.erase i)) = 0 := by
    have hu : (fillNeutral s t).card = 7 := by
      have h := fillNeutral_card s hs t
      change (fillNeutral s t).card + 2*k = 5+2*t.card at h
      omega
    have h := hIncidence (fillNeutral s t) hu
    rw [fillNeutral_full, Finset.sum_map] at h
    change (∑ i ∈ t, exteriorCoefficient B a
      (((fillNeutral s t).erase (even 5 i.val)).erase (odd 5 i.val))) = 0 at h
    calc
      _ = ∑ i ∈ t, exteriorCoefficient B a
          (((fillNeutral s t).erase (even 5 i.val)).erase (odd 5 i.val)) :=
        Finset.sum_congr rfl (fun i hi => congrArg (exteriorCoefficient B a)
          ((fillNeutral_erasePair s t i hi).symm))
      _ = 0 := h
  have he := primitiveMiddle_smallComplement k (fullPlanes_le_two s hs) hc
    (fun t => exteriorCoefficient B a (fillNeutral s t)) hrows (fullNeutral s) hfull
  change exteriorCoefficient B a (fillNeutral s (fullNeutral s)ᶜ) =
    (-1 : ℂ)^k * exteriorCoefficient B a (fillNeutral s (fullNeutral s)) at he
  rwa [hsrc] at he

#print axioms primitive_middle_neutral_complement

private theorem neutralComplement_map (s : Finset (Fin 10)) :
    ((fullNeutral s)ᶜ).map (planeEmbedding s) = emptyPlanes (n := 5) s := by
  have hmem (i : ↥(neutral s)) : i ∈ fullNeutral s ↔ i.val ∈ fullPlanes (n := 5) s := by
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

theorem fillNeutral_rotatedComplement (s : Finset (Fin 10)) :
    fillNeutral (rotatedSlots (n := 5) s) (fullNeutral (rotatedSlots (n := 5) s))ᶜ = sᶜ := by
  rw [fillNeutral, neutralComplement_map, singleSlots_rotatedSlots_eq_compl,
    emptyPlanes_rotatedSlots, ← fullPlanes_compl, slots_union]

/-- The complement coefficient of a five-slot set is the coefficient
of its rotated set, up to the primitive incidence sign. -/
theorem primitive_middle_rotated_complement (s : Finset (Fin 10)) (hs : s.card = 5)
    (hIncidence : ∀ u : Finset (Fin 10), u.card = 7 →
      ∑ i ∈ fullPlanes (n := 5) u,
        exteriorCoefficient B a ((u.erase (even 5 i)).erase (odd 5 i)) = 0) :
    exteriorCoefficient B a sᶜ =
      (-1 : ℂ)^(fullPlanes (n := 5) s).card * exteriorCoefficient B a (rotatedSlots (n := 5) s) := by
  have h := primitive_middle_neutral_complement B a (rotatedSlots (n := 5) s)
    ((rotatedSlots_card (n := 5) s).trans hs) hIncidence
  rwa [fillNeutral_rotatedComplement, fullPlanes_rotatedSlots] at h

#print axioms primitive_middle_rotated_complement

end
end Mumford.Betti
