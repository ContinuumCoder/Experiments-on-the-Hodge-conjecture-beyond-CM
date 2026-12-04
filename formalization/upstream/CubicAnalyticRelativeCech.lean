import MumfordUpstream.CubicAnalyticRelativeLaurent
import OAI.AlgebraicGeometry.Comparison.Betti.SupportCochainVanishing

/-! # Čech exactness for the holomorphic relative projective cone -/

namespace MumfordUpstream.CubicAnalyticRelativeCech

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open Laurent.SectorTo.Dolbeault Laurent.SectorSum.Dolbeault Laurent.SectorNew.Dolbeault
open SupportedCochains.Cech
open CubicAnalyticRelativeLaurent

noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I]

def fibreIndices (I : Type) [Fintype I] [DecidableEq I] : Finset (Option I) := Finset.univ.image Option.some

def punctures (basePunctured : Bool) (s : Finset I) : Finset (Option I) :=
  (if basePunctured then {none} else ∅) ∪ s.image Option.some

theorem punctures_mono (basePunctured : Bool) {s t : Finset I} (h : s ⊆ t) :
    punctures basePunctured s ⊆ punctures basePunctured t :=
  Finset.union_subset_union_right (Finset.image_mono Option.some h)

def fibreSupport (J : Finset (Option I)) : Finset I := Finset.univ.filter fun i => Option.some i ∈ J

private abbrev baseAllows (basePunctured : Bool) (J : Finset (Option I)) := none ∈ J → basePunctured = true

private theorem subset_punctures_iff (basePunctured : Bool) (s : Finset I) (J : Finset (Option I)) :
    J ⊆ punctures basePunctured s ↔ baseAllows basePunctured J ∧ fibreSupport J ⊆ s := by
  have hnone : (none : Option I) ∈ punctures basePunctured s ↔ basePunctured = true := by
    cases basePunctured <;> simp [punctures, Finset.mem_image]
  have hsome (i : I) : Option.some i ∈ punctures basePunctured s ↔ i ∈ s := by
    cases basePunctured <;> simp [punctures, Finset.mem_image]
  constructor
  · intro h
    exact ⟨fun hn => hnone.mp (h hn), fun i hi => (hsome i).mp (h (Finset.mem_filter.mp hi).2)⟩
  · rintro ⟨hp, hs⟩ j hj
    cases j with
    | none => exact hnone.mpr (hp hj)
    | some i => exact (hsome i).mpr (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩))

private abbrev Sections (basePunctured : Bool) (d : ℤ) (s : Finset I) :=
  ↥(relativeConeSections (fibreIndices I) (punctures basePunctured s) d)

abbrev relativeCochains (basePunctured : Bool) (d : ℤ) (q : ℕ) :=
  ∀ t : Fin (q + 1) → I, Sections basePunctured d (Finset.univ.image t)

def relativeSectionRestrict (basePunctured : Bool) (d : ℤ) {s t : Finset I} (h : s ⊆ t) :
    Sections basePunctured d s →ₗ[ℂ] Sections basePunctured d t :=
  (((Holomorphic.Restrictions.holomorphicFunctionRestrict
    (laurentCoordinateDomain_antitone (punctures_mono basePunctured h))).toLinearMap).comp
      (relativeConeSections (fibreIndices I) (punctures basePunctured s) d).subtype).codRestrict _
        (fun f c hc x => f.property c hc ⟨x.val, laurentCoordinateDomain_antitone (punctures_mono basePunctured h) x.property⟩)

theorem relativeSectionRestrict_apply (basePunctured : Bool) (d : ℤ) {s t : Finset I} (h : s ⊆ t)
    (f : Sections basePunctured d s) (x : laurentCoordinateDomain (punctures basePunctured t)) :
    (relativeSectionRestrict basePunctured d h f).val.val x =
      f.val.val ⟨x.val, laurentCoordinateDomain_antitone (punctures_mono basePunctured h) x.property⟩ := rfl

def relativeCechDifferential (basePunctured : Bool) (d : ℤ) (q : ℕ)
    (z : relativeCochains (I := I) basePunctured d q) : relativeCochains (I := I) basePunctured d (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    relativeSectionRestrict basePunctured d (supportCechDelete_range_subset t k) (z (supportCechDelete t k))

private def sectorCoefficients (basePunctured : Bool) (d : ℤ) (J : Finset (Option I)) :
    Submodule ℂ (Holomorphic.FunctionPure.holomorphicFunctions (⊤ : Opens (Option I → ℂ))) where
  carrier := {a | a ∈ laurentSectorCoefficients J ∧
    (∀ c : ℂ, c ≠ 0 → ∀ x : Option I → ℂ,
      laurentEntireFunction a (inverseSectorFibreScale (fibreIndices I) J c x) = c ^ d * laurentEntireFunction a x) ∧
    (¬baseAllows basePunctured J → a = 0)}
  zero_mem' := ⟨(laurentSectorCoefficients J).zero_mem, (fun c _ _ => (mul_zero (c ^ d)).symm), fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, has, haz⟩ ⟨hb, hbs, hbz⟩
    refine ⟨(laurentSectorCoefficients J).add_mem ha hb, ?_, ?_⟩
    · intro c hc x
      change laurentEntireFunction a _ + laurentEntireFunction b _ =
        c ^ d * (laurentEntireFunction a x + laurentEntireFunction b x)
      rw [has c hc x, hbs c hc x, mul_add]
    · intro h
      rw [haz h, hbz h, add_zero]
  smul_mem' := by
    rintro c a ⟨ha, hs, hz⟩
    refine ⟨(laurentSectorCoefficients J).smul_mem c ha, ?_, ?_⟩
    · intro v hv x
      change c * laurentEntireFunction a _ = v ^ d * (c * laurentEntireFunction a x)
      rw [hs v hv x]
      ring
    · intro h
      rw [hz h, smul_zero]

private abbrev Sector (basePunctured : Bool) (d : ℤ) (J : Finset (Option I)) :=
  ↥(sectorCoefficients basePunctured d J)

private abbrev SupportedSector (basePunctured : Bool) (d : ℤ) (q : ℕ) (J : Finset (Option I)) :=
  ↥(supportedCechCochains (Sector basePunctured d J) (fibreSupport J) q)

private def extractSector (basePunctured : Bool) (d : ℤ) (s : Finset I) (J : Finset (Option I)) :
    Sections basePunctured d s →+ Sector basePunctured d J where
  toFun f := by
    let F := relativeLaurentSectorEquiv (fibreIndices I) (punctures basePunctured s) d f
    exact ⟨F.val.val J, F.val.property.1 J, F.property J,
      fun h => F.val.property.2 J (fun e => h ((subset_punctures_iff basePunctured s J).mp e).1)⟩
  map_zero' := by
    apply Subtype.ext
    exact congrArg (fun F : relativeSectorSections (fibreIndices I) (punctures basePunctured s) d => F.val.val J)
      ((relativeLaurentSectorEquiv (fibreIndices I) (punctures basePunctured s) d).map_zero)
  map_add' a b := by
    apply Subtype.ext
    exact congrArg (fun F : relativeSectorSections (fibreIndices I) (punctures basePunctured s) d => F.val.val J)
      ((relativeLaurentSectorEquiv (fibreIndices I) (punctures basePunctured s) d).map_add a b)

private theorem extractSector_if_unsupported (basePunctured : Bool) (d : ℤ)
    (s : Finset I) (J : Finset (Option I)) (h : ¬fibreSupport J ⊆ s) (f : Sections basePunctured d s) :
    extractSector basePunctured d s J f = 0 := by
  apply Subtype.ext
  let F := relativeLaurentSectorEquiv (fibreIndices I) (punctures basePunctured s) d f
  exact F.val.property.2 J (fun e => h ((subset_punctures_iff basePunctured s J).mp e).2)

private theorem extractSector_restrict (basePunctured : Bool) (d : ℤ)
    {s t : Finset I} (h : s ⊆ t) (J : Finset (Option I)) (f : Sections basePunctured d s) :
    extractSector basePunctured d t J (relativeSectionRestrict basePunctured d h f) =
      extractSector basePunctured d s J f := by
  apply Subtype.ext
  exact congrArg (fun a => a.val J) (laurentSectorEquiv_restrict (punctures_mono basePunctured h) f.val)

private def sectorFamily (basePunctured : Bool) (d : ℤ) (s : Finset I)
    (f : ∀ J : Finset (Option I), Sector basePunctured d J)
    (hf : ∀ J, ¬fibreSupport J ⊆ s → f J = 0) :
    relativeSectorSections (fibreIndices I) (punctures basePunctured s) d :=
  ⟨⟨(fun J => (f J).val), ⟨(fun J => (f J).property.1), fun J h => by
    by_cases hJ : baseAllows basePunctured J
    · exact congrArg Subtype.val (hf J (fun hF => h ((subset_punctures_iff basePunctured s J).mpr ⟨hJ, hF⟩)))
    · exact (f J).property.2.2 hJ⟩⟩, fun J => (f J).property.2.1⟩

private def assembleRelativeSection (basePunctured : Bool) (d : ℤ) (s : Finset I)
    (f : ∀ J : Finset (Option I), Sector basePunctured d J)
    (hf : ∀ J, ¬fibreSupport J ⊆ s → f J = 0) : Sections basePunctured d s :=
  (relativeLaurentSectorEquiv (fibreIndices I) (punctures basePunctured s) d).symm (sectorFamily basePunctured d s f hf)

private theorem extract_assemble (basePunctured : Bool) (d : ℤ) (s : Finset I)
    (f : ∀ J : Finset (Option I), Sector basePunctured d J)
    (hf : ∀ J, ¬fibreSupport J ⊆ s → f J = 0) (J : Finset (Option I)) :
    extractSector basePunctured d s J (assembleRelativeSection basePunctured d s f hf) = f J := by
  apply Subtype.ext
  let E := relativeLaurentSectorEquiv (fibreIndices I) (punctures basePunctured s) d
  let F := sectorFamily basePunctured d s f hf
  exact congrArg (fun a => a.val.val J) (E.apply_symm_apply F)

private theorem assemble_extract (basePunctured : Bool) (d : ℤ) (s : Finset I)
    (z : Sections basePunctured d s) :
    assembleRelativeSection basePunctured d s (fun J => extractSector basePunctured d s J z)
      (fun J h => extractSector_if_unsupported basePunctured d s J h z) = z := by
  let E := relativeLaurentSectorEquiv (fibreIndices I) (punctures basePunctured s) d
  let F := sectorFamily basePunctured d s (fun J => extractSector basePunctured d s J z)
    (fun J h => extractSector_if_unsupported basePunctured d s J h z)
  have h : F = E z := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  change E.symm F = z
  exact (congrArg E.symm h).trans (E.symm_apply_apply z)

set_option maxHeartbeats 500000 in
private def relativeCechSectorEquiv (basePunctured : Bool) (d : ℤ) (q : ℕ) :
    relativeCochains (I := I) basePunctured d q ≃ (∀ J : Finset (Option I), SupportedSector basePunctured d q J) where
  toFun z J := ⟨fun t => extractSector basePunctured d (Finset.univ.image t) J (z t),
    fun t h => extractSector_if_unsupported basePunctured d (Finset.univ.image t) J h (z t)⟩
  invFun z t := assembleRelativeSection basePunctured d (Finset.univ.image t)
    (fun J => (z J).val t) (fun J h => (z J).property t h)
  left_inv z := by
    funext t
    exact assemble_extract basePunctured d (Finset.univ.image t) (z t)
  right_inv z := by
    funext J
    apply Subtype.ext
    funext t
    exact extract_assemble basePunctured d (Finset.univ.image t) (fun K => (z K).val t)
      (fun K h => (z K).property t h) J

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private theorem relativeCechSectorEquiv_differential (basePunctured : Bool) (d : ℤ) (q : ℕ)
    (z : relativeCochains (I := I) basePunctured d q) (J : Finset (Option I)) :
    relativeCechSectorEquiv basePunctured d (q + 1) (relativeCechDifferential basePunctured d q z) J =
      supportedCechDifferential (fibreSupport J) q (relativeCechSectorEquiv basePunctured d q z J) := by
  apply Subtype.ext
  funext t
  let g := extractSector basePunctured d (Finset.univ.image t) J
  change g ((relativeCechDifferential basePunctured d q z) t) = _
  rw [relativeCechDifferential, map_sum g]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul g]
  have hr := extractSector_restrict basePunctured d (supportCechDelete_range_subset t k) J (z (supportCechDelete t k))
  exact congrArg (fun u : Sector basePunctured d J => (((-1 : ℤ) ^ k.val • u) : Sector basePunctured d J)) hr

set_option backward.isDefEq.respectTransparency false in
private theorem sectorCechCycle_of_coneCycle (basePunctured : Bool) (d : ℤ) (q : ℕ)
    (z : relativeCochains (I := I) basePunctured d q)
    (hz : ∀ t, relativeCechDifferential basePunctured d q z t = 0) (J : Finset (Option I)) :
    supportedCechDifferential (fibreSupport J) q (relativeCechSectorEquiv basePunctured d q z J) = 0 := by
  apply Subtype.ext
  funext t
  let g := extractSector basePunctured d (Finset.univ.image t) J
  have h := relativeCechSectorEquiv_differential basePunctured d q z J
  have ht := congrArg (fun r : SupportedSector basePunctured d (q + 1) J => r.val t) h.symm
  exact ht.trans ((congrArg g (hz t)).trans (map_zero g))

set_option maxHeartbeats 650000 in
private theorem sectorCechCycle_has_primitive (basePunctured : Bool) (d : ℤ) (q : ℕ)
    (hq : q + 2 ≠ Fintype.card I) (J : Finset (Option I))
    (z : SupportedSector basePunctured d (q + 1) J)
    (hz : supportedCechDifferential (fibreSupport J) (q + 1) z = 0) :
    ∃ b : SupportedSector basePunctured d q J,
      supportedCechDifferential (fibreSupport J) q b = z := by
  exact SupportCochainVanishing.Cech.supportedCechCycle_has_primitive_of_card_ne
    (ι := I) (V := Sector basePunctured d J) (fibreSupport J) q hq z hz

set_option maxHeartbeats 900000 in
/-- Outside the top fibre degree, a positive-degree holomorphic relative
twist cocycle has a holomorphic primitive over a full or punctured base line. -/
theorem positiveRelativeCechCocycle_boundary (basePunctured : Bool) (d : ℤ) (q : ℕ)
    (hq : q + 2 ≠ Fintype.card I) (z : relativeCochains (I := I) basePunctured d (q + 1))
    (hz : ∀ t, relativeCechDifferential basePunctured d (q + 1) z t = 0) :
    ∃ b : relativeCochains (I := I) basePunctured d q,
      relativeCechDifferential basePunctured d q b = z := by
  let e := relativeCechSectorEquiv (I := I) basePunctured d q
  let e' := relativeCechSectorEquiv (I := I) basePunctured d (q + 1)
  have hB (J : Finset (Option I)) : ∃ b : SupportedSector basePunctured d q J,
      supportedCechDifferential (fibreSupport J) q b = e' z J :=
    sectorCechCycle_has_primitive basePunctured d q hq J (e' z J)
      (sectorCechCycle_of_coneCycle basePunctured d (q + 1) z hz J)
  let B : ∀ J : Finset (Option I), SupportedSector basePunctured d q J := fun J => (hB J).choose
  let b : relativeCochains (I := I) basePunctured d q := e.symm B
  refine ⟨b, ?_⟩
  apply e'.injective
  funext J
  have hb : e b J = B J := congrFun (e.apply_symm_apply B) J
  have hd : e' (relativeCechDifferential basePunctured d q b) J =
      supportedCechDifferential (fibreSupport J) q (e b J) :=
    relativeCechSectorEquiv_differential basePunctured d q b J
  have hBc : supportedCechDifferential (fibreSupport J) q (B J) = e' z J := (hB J).choose_spec
  rw [hd, hb, hBc]

private theorem supportedZeroCocycle_equal {V : Type} [AddCommGroup V] {s : Finset I}
    (f : supportedCechCochains V s 0) (h : supportedCechDifferential s 0 f = 0) (a b : I) :
    f.val (fun _ => a) = f.val (fun _ => b) := by
  let t : Fin 2 → I := ![b, a]
  have h₀ : supportCechDelete t (0 : Fin 2) = fun _ => a := by
    funext i
    obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
    rfl
  have h₁ : supportCechDelete t (1 : Fin 2) = fun _ => b := by
    funext i
    obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
    rfl
  have he := congrArg (fun u : supportedCechCochains V s 1 => u.val t) h
  rw [supportedCechDifferential_apply, Fin.sum_univ_two, h₀, h₁] at he
  change ((-1 : ℤ) ^ (0 : ℕ)) • f.val (fun _ => a) +
    ((-1 : ℤ) ^ (1 : ℕ)) • f.val (fun _ => b) = 0 at he
  apply sub_eq_zero.mp
  simpa only [pow_zero, pow_one, one_zsmul, neg_one_zsmul, sub_eq_add_neg] using he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The negative-degree holomorphic relative cone model has no global
sections on an ordinary or punctured base chart. -/
theorem negativeRelativeCechZeroCocycle_zero [Nontrivial I] (basePunctured : Bool) {d : ℤ}
    (hd : d < 0) (z : relativeCochains (I := I) basePunctured d 0)
    (hz : ∀ t, relativeCechDifferential basePunctured d 0 z t = 0) :
    ∀ t, z t = 0 := by
  let Z := relativeCechSectorEquiv basePunctured d 0 z
  have hs (J : Finset (Option I)) : supportedCechDifferential (fibreSupport J) 0 (Z J) = 0 :=
    sectorCechCycle_of_coneCycle basePunctured d 0 z hz J
  intro t
  let E := relativeLaurentSectorEquiv (fibreIndices I) (punctures basePunctured (Finset.univ.image t)) d
  apply E.injective
  rw [E.map_zero]
  apply Subtype.ext
  apply Subtype.ext
  funext J
  by_cases hJ : (fibreSupport J).Nonempty
  · obtain ⟨a, ha⟩ := hJ
    obtain ⟨b, hb⟩ := exists_ne a
    have hb0 : (Z J).val (fun _ => b) = 0 := (Z J).property _ (fun h => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (h ha)
      exact hb hi)
    have et : t = fun _ => t 0 := by
      funext i
      congr 1
      exact Fin.eq_zero i
    have ht : (Z J).val t = 0 := (congrArg (Z J).val et).trans
      ((supportedZeroCocycle_equal (Z J) (hs J) (t 0) b).trans hb0)
    exact congrArg Subtype.val ht
  · have hdis : Disjoint (fibreIndices I) J := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hJ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    exact relativeSector_without_negative_fibre_zero (fibreIndices I)
      (punctures basePunctured (Finset.univ.image t)) hd (E (z t)) J hdis

open OAI.AlgebraicGeometry.SheafCohomology.Projective.CechTupleAlternatingHomotopy
open TupleCochainBoundary.Cech

private theorem supportedDifferential_square {V : Type} [AddCommGroup V] (s : Finset I) (q : ℕ)
    (z : supportedCechCochains V s q) :
    supportedCechDifferential s (q + 1) (supportedCechDifferential s q z) = 0 := by
  apply Subtype.ext
  funext t
  change (supportedCechDifferential s (q + 1) (supportedCechDifferential s q z)).val t = 0
  rw [← tupleCochainPairing_boundaryBasis]
  have hb : cechTupleBoundaryBasis (q + 1) t = cechTupleBoundary (q + 1) (Finsupp.single t 1) := by
    rw [cechTupleBoundary_single, one_smul]
  rw [hb, ← tupleCochainPairing_boundary, cechTupleBoundary_boundary, map_zero]

set_option maxHeartbeats 800000 in
theorem relativeCechDifferential_square (basePunctured : Bool) (d : ℤ) (q : ℕ)
    (z : relativeCochains (I := I) basePunctured d q) :
    relativeCechDifferential basePunctured d (q + 1) (relativeCechDifferential basePunctured d q z) = 0 := by
  apply (relativeCechSectorEquiv basePunctured d (q + 2)).injective
  funext J
  rw [relativeCechSectorEquiv_differential, relativeCechSectorEquiv_differential]
  have h := supportedDifferential_square (fibreSupport J) q (relativeCechSectorEquiv basePunctured d q z J)
  have e : relativeCechSectorEquiv basePunctured d (q + 2) 0 J = 0 := by
    apply Subtype.ext
    funext t
    exact (extractSector basePunctured d (Finset.univ.image t) J).map_zero
  exact h.trans e.symm

private theorem weightedSum_sub {K V : Type} [Fintype K] [AddCommGroup V] {W : K → Type}
    [∀ k, AddCommGroup (W k)] (r : ∀ k, W k → V)
    (a b : ∀ k, W k) (c : K → ℤ)
    (h : ∀ k, r k (a k - b k) = r k (a k) - r k (b k)) :
    (∑ k, c k • r k (a k - b k)) = (∑ k, c k • r k (a k)) - (∑ k, c k • r k (b k)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [h, smul_sub]

set_option maxHeartbeats 650000 in
theorem relativeCechDifferential_sub (basePunctured : Bool) (d : ℤ) (q : ℕ)
    (z w : relativeCochains (I := I) basePunctured d q) :
    relativeCechDifferential basePunctured d q (z - w) =
      relativeCechDifferential basePunctured d q z - relativeCechDifferential basePunctured d q w := by
  funext t
  let V := Sections basePunctured d (Finset.univ.image t)
  let W (k : Fin (q + 2)) := Sections basePunctured d (Finset.univ.image (supportCechDelete t k))
  let f (k : Fin (q + 2)) : W k := z (supportCechDelete t k)
  let g (k : Fin (q + 2)) : W k := w (supportCechDelete t k)
  let r (k : Fin (q + 2)) :
      W k →ₗ[ℂ] V := relativeSectionRestrict basePunctured d (supportCechDelete_range_subset t k)
  exact weightedSum_sub (fun k => r k) f g (fun k => (-1 : ℤ) ^ k.val)
    (fun k => by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      rfl)

#print axioms positiveRelativeCechCocycle_boundary
#print axioms negativeRelativeCechZeroCocycle_zero
#print axioms relativeCechDifferential_square

end

end MumfordUpstream.CubicAnalyticRelativeCech
