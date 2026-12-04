import Mumford.CyclicPeriodBranchMotionLift
import MumfordUpstream.CyclicPeriodBranchStabilizer
import MumfordUpstream.CyclicPeriodConnected

/-! Every pair of distinct branch configurations is connected through
distinct configurations. Local branch motion therefore identifies all
compact normalizations by deck-equivariant homeomorphisms. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Filter Set Topology Metric Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

private abbrev Config := {p : IncidenceIndex → ℂ // Function.Injective p}

theorem branchConfiguration_isPathConnectedSpace : PathConnectedSpace Config := by
  classical
  let p₀ : Config := ⟨fun i => ((Fintype.equivFin IncidenceIndex i).val : ℂ),
    fun _ _ h => (Fintype.equivFin IncidenceIndex).injective (Fin.ext (Nat.cast_injective h))⟩
  refine ⟨⟨p₀⟩,fun p q => ?_⟩
  let d (i : IncidenceIndex) := q.val i - p.val i
  let T (z : ℂ) (i : IncidenceIndex) := p.val i + z * d i
  let Bad := range (fun ij : IncidenceIndex × IncidenceIndex =>
    (p.val ij.2 - p.val ij.1) / (d ij.1 - d ij.2))
  let A := {z : ℂ | Function.Injective (T z)}
  have hBad : Aᶜ ⊆ Bad := by
    intro z hz
    simp only [A, mem_compl_iff, mem_setOf_eq, Function.Injective, not_forall, not_imp] at hz
    obtain ⟨i,j,hij,hne⟩ := hz
    have hd : d i - d j ≠ 0 := by
      intro h
      have hs := sub_eq_zero.mp h
      change p.val i + z * d i = p.val j + z * d j at hij
      rw [hs] at hij
      exact hne (p.property (add_right_cancel hij))
    refine ⟨(i,j),?_⟩
    change (p.val j - p.val i) / (d i - d j) = z
    apply (div_eq_iff hd).mpr
    change p.val i + z * d i = p.val j + z * d j at hij
    rw [mul_sub]
    linear_combination -hij
  have hA : IsPathConnected A := by
    have hc : (Aᶜ).Countable := ((finite_range _).subset hBad).countable
    have hDim : 1 < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
      norm_num
    simpa only [compl_compl] using hc.isPathConnected_compl_of_one_lt_rank hDim
  have hT₀ : T 0 = p.val := by funext i; simp [T]
  have hT₁ : T 1 = q.val := by funext i; simp [T,d]
  have h₀ : (0 : ℂ) ∈ A := by change Function.Injective (T 0); rw [hT₀]; exact p.property
  have h₁ : (1 : ℂ) ∈ A := by change Function.Injective (T 1); rw [hT₁]; exact q.property
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨0,h₀⟩ : A) ⟨1,h₁⟩
  let f (z : A) : Config := ⟨T z.val,z.property⟩
  have hf : Continuous f := (continuous_pi fun _ => continuous_const.add
    (continuous_subtype_val.mul continuous_const)).subtype_mk _
  exact ⟨(γ.map hf).cast (Subtype.ext hT₀).symm (Subtype.ext hT₁).symm⟩

private abbrev X (b : CoverType) (p : Config) := schemePointSpace (compactPeriodOver b p.val p.property)

private def SameDeckCover (b : CoverType) (p q : Config) : Prop :=
  ∃ E : X b p ≃ₜ X b q, ∀ (z : ℂ) (hz : z ^ b.coverDegree = 1) (x : X b p),
    E (compactPeriodDeckPointMap b p.val p.property z hz x) =
      compactPeriodDeckPointMap b q.val q.property z hz (E x)

private theorem SameDeckCover.refl (b : CoverType) (p : Config) : SameDeckCover b p p :=
  ⟨Homeomorph.refl _,fun _ _ _ => rfl⟩

private theorem SameDeckCover.symm {b : CoverType} {p q : Config} :
    SameDeckCover b p q → SameDeckCover b q p := by
  rintro ⟨E,hE⟩
  refine ⟨E.symm,fun z hz x => E.injective ?_⟩
  rw [E.apply_symm_apply,hE,E.apply_symm_apply]

private theorem SameDeckCover.trans {b : CoverType} {p q r : Config} :
    SameDeckCover b p q → SameDeckCover b q r → SameDeckCover b p r := by
  rintro ⟨E,hE⟩ ⟨F,hF⟩
  exact ⟨E.trans F,fun z hz x => (congrArg F (hE z hz x)).trans (hF z hz (E x))⟩

private theorem eventually_sameDeckCover (b : CoverType) (p : Config) :
    ∀ᶠ q in 𝓝 p, SameDeckCover b p q := by
  obtain ⟨r,hr,hNear⟩ := eventually_exists_branch_homeomorph_and_cover_lift b p.val p.property
    ∅ isCompact_empty (empty_subset _)
  have hP := (continuous_subtype_val.continuousAt (x := p)).tendsto.eventually hNear
  filter_upwards [hP] with q hq
  obtain ⟨Φ,u,_,_,_,_,G,hG⟩ := hq
  obtain ⟨E,_,hE⟩ := exists_compactPeriodHomeomorph_extend b p.property q.property G
  refine ⟨E,fun z hz => hE z hz (fun y => ?_)⟩
  apply Subtype.ext
  change (G (rotateCoverPoint b p.val z hz y)).val = _
  rw [hG (rotateCoverPoint b p.val z hz y)]
  change (Φ y.val.1,u y.val.1 * (z*y.val.2)) = ((G y).val.1,z*(G y).val.2)
  rw [hG y]
  congr 1
  ring

/-- Deck-equivariant compact markings between arbitrary ordered branch
configurations, in particular from a real reference to any period chart. -/
theorem exists_compactPeriod_deckMarking (b : CoverType) (p q : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ E : schemePointSpace (compactPeriodOver b p hp) ≃ₜ schemePointSpace (compactPeriodOver b q hq),
      ∀ (z : ℂ) (hz : z ^ b.coverDegree = 1) (x : schemePointSpace (compactPeriodOver b p hp)),
        E (compactPeriodDeckPointMap b p hp z hz x) = compactPeriodDeckPointMap b q hq z hz (E x) := by
  let : PathConnectedSpace Config := branchConfiguration_isPathConnectedSpace
  let p₀ : Config := ⟨p,hp⟩
  let q₀ : Config := ⟨q,hq⟩
  let S : Set Config := {r | SameDeckCover b p₀ r}
  have hS : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro r hr
      filter_upwards [eventually_sameDeckCover b r] with s hs
      exact fun h => hr (SameDeckCover.trans h (SameDeckCover.symm hs))
    · apply isOpen_iff_mem_nhds.mpr
      intro r hr
      filter_upwards [eventually_sameDeckCover b r] with s hs
      exact SameDeckCover.trans hr hs
  have hAll := hS.eq_univ ⟨p₀,SameDeckCover.refl b p₀⟩
  have hq₀ : q₀ ∈ S := hAll.symm ▸ mem_univ q₀
  exact hq₀

#print axioms exists_compactPeriod_deckMarking

end

end MumfordUpstream.CyclicPeriodCompactCurve
