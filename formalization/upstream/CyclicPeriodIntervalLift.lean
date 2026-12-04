import MumfordUpstream.CyclicPeriodIntervalEndpoint
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-! Lifts of regularized interval paths on the actual cyclic curve.
The open lift extends to both ramification endpoints in the compact model. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Filter Function Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- A finite path in the parameter line with branch-free interior lifts
from any specified interior sheet to a continuous closed interval in
the native compact normalization. -/
theorem exists_compactPeriod_interval_lift {a d : ℝ} (had : a < d)
    (t : ℝ → ℂ) (ht : Continuous t) (hOpen : ∀ s ∈ Ioo a d, t s ∉ range p)
    (s₀ : Ioo a d) (z₀ : unbranchedCover b p) (hz₀ : z₀.val.1 = t s₀.val) :
    ∃ (z : C((Icc a d : Set ℝ), schemeComplexPoints (compactPeriodOver b p hp)))
      (lift : C((Ioo a d : Set ℝ), unbranchedCover b p)),
      lift s₀ = z₀ ∧
      (∀ s : Ioo a d, z ⟨s.val, Ioo_subset_Icc_self s.property⟩ =
        compactPeriodPathInclusion b p hp (lift s)) ∧
      ∀ s : Icc a d, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (z s) =
        finiteParameterPoint (t s.val) := by
  let X := schemeComplexPoints (compactPeriodOver b p hp)
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let A := (Ioo a d : Set ℝ)
  let C := (Icc a d : Set ℝ)
  let f : C(A, unbranchedBase p) :=
    ⟨fun s => ⟨t s.val, hOpen s.val s.property⟩, (ht.comp continuous_subtype_val).subtype_mk _⟩
  let : ContractibleSpace A := (convex_Ioo a d).contractibleSpace ⟨s₀.val,s₀.property⟩
  let : LocallyPathConnectedSpace A := isOpen_Ioo.locallyPathConnectedSpace
  have h₀ : unbranchedProjection b p z₀ = f s₀ := Subtype.ext hz₀
  obtain ⟨lift,⟨hl₀,hLift⟩,_⟩ := (isCoveringMap_unbranchedProjection b p).existsUnique_continuousMap_lifts
    (A := A) f s₀ z₀ h₀
  let j := compactPeriodPathInclusion b p hp
  let F (s : ℝ) : X := if hs : s ∈ A then j (lift ⟨s,hs⟩) else j z₀
  have hF (s : A) : F s.val = j (lift s) := dif_pos s.property
  have hFC : ContinuousOn F A := (continuousOn_iff_continuous_domRestrict).mpr
    ((j.hom.continuous.comp lift.continuous).congr (fun s => (hF s).symm))
  have hP (s : ℝ) (hs : s ∈ A) : q (F s) = finiteParameterPoint (t s) := by
    rw [hF ⟨s,hs⟩]
    have he := congrArg (fun k : unbranchedBase p => k.val) (congrFun hLift ⟨s,hs⟩)
    change (lift ⟨s,hs⟩).val.1 = t s at he
    change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (compactPeriodPathInclusion b p hp (lift ⟨s,hs⟩)) = _
    rw [compactPeriodProjection_pathInclusion, he]
  obtain ⟨x₁,⟨hqa,ha⟩,_⟩ :=
    compactPeriod_interval_endpoint_limit b p hp had (Or.inl rfl) t ht.continuousAt F hFC hP
  obtain ⟨x₂,⟨hqd,hd⟩,_⟩ :=
    compactPeriod_interval_endpoint_limit b p hp had (Or.inr rfl) t ht.continuousAt F hFC hP
  let G := Function.update F a x₁
  let J := Function.update G d x₂
  have hIco : ((Ico a d : Set ℝ) \ {a}) = A := by
    ext s
    simp only [Set.mem_sdiff, mem_Ico, mem_singleton_iff, A, mem_Ioo]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨lt_of_le_of_ne h₁ (Ne.symm h₃),h₂⟩
    · exact fun ⟨h₁,h₂⟩ => ⟨⟨h₁.le,h₂⟩,h₁.ne.symm⟩
  have hIcc : (C \ {d}) = Ico a d := by
    ext s
    simp only [Set.mem_sdiff, C, mem_Icc, mem_singleton_iff, mem_Ico]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨h₁,lt_of_le_of_ne h₂ h₃⟩
    · exact fun ⟨h₁,h₂⟩ => ⟨⟨h₁,h₂.le⟩,h₂.ne⟩
  have hGC : ContinuousOn G (Ico a d) := by
    apply continuousOn_update_iff.mpr
    rw [hIco]
    exact ⟨hFC, fun _ => ha⟩
  have hFilter : 𝓝[Ico a d] d = 𝓝[A] d := by
    apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
    filter_upwards [Ioi_mem_nhds had] with s hs
    change (a ≤ s ∧ s < d) = (a < s ∧ s < d)
    exact propext (and_congr_left (fun _ => ⟨fun _ => hs, le_of_lt⟩))
  have hJ : ContinuousOn J C := by
    apply continuousOn_update_iff.mpr
    rw [hIcc, hFilter]
    refine ⟨hGC, fun _ => hd.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Function.update_of_ne (mem_Ioo.mp hs).1.ne.symm x₁ F).symm
  let z : C(C, X) := ⟨C.domRestrict J, continuousOn_iff_continuous_domRestrict.mp hJ⟩
  have hJint (s : A) : J s.val = F s.val := by
    change Function.update (Function.update F a x₁) d x₂ s.val = _
    rw [Function.update_of_ne (mem_Ioo.mp s.property).2.ne,
      Function.update_of_ne (mem_Ioo.mp s.property).1.ne.symm]
  refine ⟨z,lift,hl₀, fun s => (hJint s).trans (hF s), fun s => ?_⟩
  change q (J s.val) = finiteParameterPoint (t s.val)
  by_cases hsD : s.val = d
  · rw [hsD, show J d = x₂ from Function.update_self d x₂ G]
    exact hqd
  by_cases hsA : s.val = a
  · rw [hsA, show J a = x₁ from
      (Function.update_of_ne had.ne x₂ G).trans (Function.update_self a x₁ F)]
    exact hqa
  · have hs : s.val ∈ A := ⟨lt_of_le_of_ne s.property.1 (Ne.symm hsA),lt_of_le_of_ne s.property.2 hsD⟩
    rw [hJint ⟨s.val,hs⟩]
    exact hP s.val hs

#print axioms exists_compactPeriod_interval_lift

end

end MumfordUpstream.CyclicPeriodCompactCurve
