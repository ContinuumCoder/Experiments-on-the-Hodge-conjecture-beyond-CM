import MumfordUpstream.CurveCrossingCarrier
import MumfordUpstream.RelativeIntervalSubdivision

/-! In an isolated polar square the actual difference cycle projects to
one signed horizontal edge of the transverse relative pair. -/

namespace MumfordUpstream

open CategoryTheory Set TopologicalSpace Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

private abbrev square (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R
private abbrev strip (R : ℝ) := Ioo (-R) R ×ˢ Ioo (-(R/2)) (R/2)
private abbrev Rational := ModuleCat.of ℚ ℚ

/-- In any carrying open having the prescribed section in an isolated
square, the projected difference class is the negative of the clipped
crossing edge. -/
theorem exists_clipped_straightLift_relative_class_of_section
    (X : TopCat) [T2Space X] (P : OpenPartialHomeomorph (ℝ × ℝ) X)
    (R : ℝ) (hR : 0 < R) (hBox : square R ⊆ P.source)
    (a c : TopCat.I ⟶ X) (hc₀ : c 0 = a 0) (hc₁ : c 1 = a 1)
    (U : Opens X) (hU : Set.range a ∪ Set.range c ⊆ U)
    (hSect : ∀ z ∈ square R, P z ∈ U ↔ z.2 ∈ Ioo (-(R/2)) (R/2))
    (hAvoid : ∀ s : TopCat.I, c s ∉ P '' square R)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (hτMono : StrictMono τ)
    (hForward : ∀ v ∈ Icc (-R) R,
      ∃ hv : τ v ∈ Icc (0 : ℝ) 1, P (v,0) = a (ULift.up ⟨τ v,hv⟩))
    (hBackward : ∀ z ∈ square R, ∀ w : TopCat.I, P z = a w → w.down.val = τ z.1) :
    ∃ (W : Opens U) (C : Set U)
      (e : ↥(strip R) ≃ₜ W) (aU cU : TopCat.I ⟶ TopCat.of U)
      (h₀ : cU 0 = aU 0) (h₁ : cU 1 = aU 1),
      IsClosed C ∧ C ⊆ W ∧
      aU ≫ subspaceInclusion X (U : Set X) = a ∧
      cU ≫ subspaceInclusion X (U : Set X) = c ∧
      (∀ z : strip R, (e z).val.val = P z.val) ∧
      (∀ z : strip R, (e z).val ∈ C ↔ z.val.1 ∈ Icc (-(R/4)) (R/4)) ∧
      let j := subspaceInclusion (TopCat.of U) (W : Set U)
      let A : Set W := j ⁻¹' Cᶜ
      ∃ (p : TopCat.I ⟶ TopCat.of W) (hp₀ : p 0 ∈ A) (hp₁ : p 1 ∈ A),
      (e.symm (p 0)).val = (-(R/2),0) ∧ (e.symm (p 1)).val = (R/2,0) ∧
      HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of U) Cᶜ) 1
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀ h₁)) =
      -HomologicalComplex.homologyMap
        (relativeScalarChainsMap ℚ j (A := A) (B := Cᶜ) (fun _ hs => hs)) 1
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) := by
  let w := R/2
  let k := R/4
  have hw : 0 < w := half_pos hR
  have hwR : w < R := half_lt_self hR
  have hk : k < w := by dsimp [k,w]; linarith
  obtain ⟨W,C,hC,hCW,e,he,heC⟩ :=
    exists_crossing_cut_of_section U P R w k hwR (hk.trans hwR) hBox hSect
  let aU : TopCat.I ⟶ TopCat.of U := TopCat.ofHom ⟨fun s => ⟨a s,hU (Or.inl ⟨s,rfl⟩)⟩,
    a.hom.continuous.subtype_mk _⟩
  let cU : TopCat.I ⟶ TopCat.of U := TopCat.ofHom ⟨fun s => ⟨c s,hU (Or.inr ⟨s,rfl⟩)⟩,
    c.hom.continuous.subtype_mk _⟩
  have h₀ : cU 0 = aU 0 := Subtype.ext hc₀
  have h₁ : cU 1 = aU 1 := Subtype.ext hc₁
  refine ⟨W,C,e,aU,cU,h₀,h₁,hC,hCW,rfl,rfl,he,heC,?_⟩
  have hBounds (z : strip R) : z.val ∈ square R :=
    ⟨⟨z.property.1.1.le,z.property.1.2.le⟩,
      ⟨(neg_le_neg hwR.le).trans z.property.2.1.le,z.property.2.2.le.trans hwR.le⟩⟩
  have hNoCut (s : TopCat.I) : cU s ∈ Cᶜ := by
    intro h
    let z := e.symm ⟨cU s,hCW h⟩
    have hEq : P z.val = c s := (he z).symm.trans
      (congrArg (fun y : W => y.val.val) (e.apply_symm_apply ⟨cU s,hCW h⟩))
    exact hAvoid s ⟨z.val,hBounds z,hEq⟩
  have hCutTime (s : TopCat.I) (h : aU s ∈ C) : s.down.val ∈ Icc (τ (-k)) (τ k) := by
    let z := e.symm ⟨aU s,hCW h⟩
    have hz' : (e z).val ∈ C := by
      rw [show e z = ⟨aU s,hCW h⟩ from e.apply_symm_apply _]
      exact h
    have hz := (heC z).mp hz'
    have hEq : P z.val = a s := (he z).symm.trans
      (congrArg (fun y : W => y.val.val) (e.apply_symm_apply ⟨aU s,hCW h⟩))
    rw [hBackward z.val (hBounds z) s hEq]
    exact ⟨hτMono.monotone hz.1,hτMono.monotone hz.2⟩
  have hw₀ : -w ∈ Icc (-R) R := ⟨(neg_lt_neg hwR).le,(neg_lt_zero.mpr hw).le.trans hR.le⟩
  have hw₁ : w ∈ Icc (-R) R := ⟨(neg_lt_zero.mpr hR).le.trans hw.le,hwR.le⟩
  obtain ⟨ht₀,hAxis₀⟩ := hForward (-w) hw₀
  obtain ⟨ht₁,hAxis₁⟩ := hForward w hw₁
  let t₀ : unitInterval := ⟨τ (-w),ht₀⟩
  let t₁ : unitInterval := ⟨τ w,ht₁⟩
  have ht : t₀ ≤ t₁ := (hτMono (neg_lt_self hw)).le
  let cuts := threeIntervalCuts t₀ t₁
  let pU := affineTimePath t₀ t₁ ≫ aU
  have hOut₀ (s : TopCat.I) (hs : s.down.val ≤ τ (-w)) : aU s ∈ Cᶜ :=
    fun h => (not_le.mpr (hτMono (neg_lt_neg hk))) ((hCutTime s h).1.trans hs)
  have hOut₁ (s : TopCat.I) (hs : τ w ≤ s.down.val) : aU s ∈ Cᶜ :=
    fun h => (not_le.mpr (hτMono hk)) (hs.trans (hCutTime s h).2)
  have hMid (s : TopCat.I) : pU s ∈ W := by
    let t := affineTimePath t₀ t₁ s
    have htime : t.down.val ∈ Icc (τ (-w)) (τ w) := affineTimePath_between t₀ t₁ ht s
    obtain ⟨v,hv,hvt⟩ := intermediate_value_Icc (neg_lt_self hw).le hτ.continuousOn htime
    have hv' : v ∈ Icc (-R) R := ⟨(neg_lt_neg hwR).le.trans hv.1,hv.2.trans hwR.le⟩
    obtain ⟨hVal,hPt⟩ := hForward v hv'
    have hTime : ULift.up (⟨τ v,hVal⟩ : unitInterval) = t := by
      apply ULift.ext
      exact Subtype.ext hvt
    let z : strip R := ⟨(v,0),⟨⟨(neg_lt_neg hwR).trans_le hv.1,hv.2.trans_lt hwR⟩,
      ⟨neg_lt_zero.mpr hw,hw⟩⟩⟩
    have hEq : (e z).val = pU s := Subtype.ext ((he z).trans
      (hPt.trans (congrArg a hTime)))
    exact hEq ▸ (e z).property
  let p : TopCat.I ⟶ TopCat.of W := TopCat.ofHom ⟨fun s => ⟨pU s,hMid s⟩,
    pU.hom.continuous.subtype_mk _⟩
  let j := subspaceInclusion (TopCat.of U) (W : Set U)
  have hpj : p ≫ j = pU := rfl
  have hPA : pU 0 ∈ Cᶜ := by
    change aU (affineTimePath t₀ t₁ 0) ∈ Cᶜ
    rw [(affineTimePath_endpoint t₀ t₁).1]
    exact hOut₀ _ le_rfl
  have hPB : pU 1 ∈ Cᶜ := by
    change aU (affineTimePath t₀ t₁ 1) ∈ Cᶜ
    rw [(affineTimePath_endpoint t₀ t₁).2]
    exact hOut₁ _ le_rfl
  refine ⟨p,hPA,hPB,?_,?_,?_⟩
  · let z : strip R := ⟨(-w,0),⟨⟨neg_lt_neg hwR,(neg_lt_zero.mpr hw).trans hR⟩,
      ⟨neg_lt_zero.mpr hw,hw⟩⟩⟩
    have heq : e z = p 0 := by
      apply Subtype.ext
      apply Subtype.ext
      change (e z).val.val = a (affineTimePath t₀ t₁ 0)
      rw [he z,(affineTimePath_endpoint t₀ t₁).1]
      exact hAxis₀
    rw [← heq,e.symm_apply_apply]
  · let z : strip R := ⟨(w,0),⟨⟨(neg_lt_zero.mpr hR).trans hw,hwR⟩,⟨neg_lt_zero.mpr hw,hw⟩⟩⟩
    have heq : e z = p 1 := by
      apply Subtype.ext
      apply Subtype.ext
      change (e z).val.val = a (affineTimePath t₀ t₁ 1)
      rw [he z,(affineTimePath_endpoint t₀ t₁).2]
      exact hAxis₁
    rw [← heq,e.symm_apply_apply]
  · let A : Set W := j ⁻¹' Cᶜ
    let hj : Set.MapsTo j A Cᶜ := fun _ hs => hs
    have hMap :
        HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ j hj) 1
          (ChainRepresentatives.chainClass _ 1 (relativePathCycle p hPA hPB)) =
        ChainRepresentatives.chainClass _ 1 (relativePathCycle pU hPA hPB) :=
      relativePathClass_map j hj p hPA hPB
    have hP₀ : (affineTimePath (cuts 1) (cuts 2) ≫ aU) 0 ∈ Cᶜ := by
      simpa [cuts,threeIntervalCuts,pU] using hPA
    have hP₁ : (affineTimePath (cuts 1) (cuts 2) ≫ aU) 1 ∈ Cᶜ := by
      simpa [cuts,threeIntervalCuts,pU] using hPB
    have hSub := relativeProjection_periodPathsDifference_eq_selected_edge Cᶜ aU cU h₀ h₁ cuts 2 1
      (by decide) (by simp [cuts,threeIntervalCuts]) (by simp [cuts,threeIntervalCuts])
      (threeIntervalCuts_monotone t₀ t₁ ht) hNoCut ?_ hP₀ hP₁
    · refine (?_ : _ = -ChainRepresentatives.chainClass _ 1
        (relativePathCycle pU hPA hPB)).trans (congrArg Neg.neg hMap.symm)
      simpa [cuts,threeIntervalCuts] using hSub
    · intro i hi hne s
      have he : i = 0 ∨ i = 2 := by omega
      rcases he with rfl | rfl
      · have hB := (affineTimePath_between (0 : unitInterval) t₀ bot_le s).2
        simpa [cuts,threeIntervalCuts] using hOut₀ (affineTimePath 0 t₀ s) hB
      · have hB := (affineTimePath_between t₁ (1 : unitInterval) le_top s).1
        simpa [cuts,threeIntervalCuts] using hOut₁ (affineTimePath t₁ 1 s) hB

/-- For one lifted edge, choose the carrying open and compute the
relative path class in its transverse cut. -/
theorem exists_clipped_straightLift_relative_class
    (X : TopCat) [T2Space X] (P : OpenPartialHomeomorph (ℝ × ℝ) X)
    (R : ℝ) (hR : 0 < R) (hBox : square R ⊆ P.source)
    (a c : TopCat.I ⟶ X) (hc₀ : c 0 = a 0) (hc₁ : c 1 = a 1)
    (hAxis : ∀ z ∈ square R, P z ∈ Set.range a → z.2 = 0)
    (hAvoid : ∀ s : TopCat.I, c s ∉ P '' square R)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (hτMono : StrictMono τ)
    (hForward : ∀ v ∈ Icc (-R) R,
      ∃ hv : τ v ∈ Icc (0 : ℝ) 1, P (v,0) = a (ULift.up ⟨τ v,hv⟩))
    (hBackward : ∀ z ∈ square R, ∀ w : TopCat.I, P z = a w → w.down.val = τ z.1) :
    ∃ (U : Opens X) (W : Opens U) (C : Set U)
      (e : ↥(strip R) ≃ₜ W) (aU cU : TopCat.I ⟶ TopCat.of U)
      (h₀ : cU 0 = aU 0) (h₁ : cU 1 = aU 1),
      IsClosed C ∧ C ⊆ W ∧
      aU ≫ subspaceInclusion X (U : Set X) = a ∧
      cU ≫ subspaceInclusion X (U : Set X) = c ∧
      (∀ z ∈ square R, P z ∈ U ↔ z.2 ∈ Ioo (-(R/2)) (R/2)) ∧
      (∀ z : strip R, (e z).val.val = P z.val) ∧
      (∀ z : strip R, (e z).val ∈ C ↔ z.val.1 ∈ Icc (-(R/4)) (R/4)) ∧
      let j := subspaceInclusion (TopCat.of U) (W : Set U)
      let A : Set W := j ⁻¹' Cᶜ
      ∃ (p : TopCat.I ⟶ TopCat.of W) (hp₀ : p 0 ∈ A) (hp₁ : p 1 ∈ A),
      (e.symm (p 0)).val = (-(R/2),0) ∧ (e.symm (p 1)).val = (R/2,0) ∧
      HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ (TopCat.of U) Cᶜ) 1
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀ h₁)) =
      -HomologicalComplex.homologyMap
        (relativeScalarChainsMap ℚ j (A := A) (B := Cᶜ) (fun _ hs => hs)) 1
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) := by
  let S := Set.range a ∪ Set.range c
  have hS (z : ℝ × ℝ) (hz : z ∈ square R) (h : P z ∈ S) : z.2 = 0 := by
    rcases h with h | ⟨s,hs⟩
    · exact hAxis z hz h
    · exact False.elim (hAvoid s ⟨z,hz,hs.symm⟩)
  let G : Opens X := ⟨Set.univ,isOpen_univ⟩
  have hPair : Pairwise (fun i j : Unit => Disjoint (P '' square R) (P '' square R)) := by
    intro i j h
    exact False.elim (h (Subsingleton.elim i j))
  obtain ⟨U,hU,_,hSectFamily⟩ := exists_crossing_carrier_family (fun _ : Unit => P)
    (fun _ => R) (fun _ => R/2) (fun _ => half_pos hR) (fun _ => half_lt_self hR)
    (fun _ => hBox) hPair S (fun _ => hS) G (Set.subset_univ S) (fun _ _ _ _ => Set.mem_univ _)
  obtain ⟨W,C,e,aU,cU,h₀,h₁,hC,hCW,ha,hc,he,heC,hRest⟩ :=
    exists_clipped_straightLift_relative_class_of_section X P R hR hBox a c hc₀ hc₁
      U hU (hSectFamily ()) hAvoid τ hτ hτMono hForward hBackward
  exact ⟨U,W,C,e,aU,cU,h₀,h₁,hC,hCW,ha,hc,hSectFamily (),he,heC,hRest⟩

#print axioms exists_clipped_straightLift_relative_class_of_section
#print axioms exists_clipped_straightLift_relative_class

/-- The first coordinate wall evaluates to one on the clipped horizontal
edge of a transverse cut. -/
theorem exists_clippedStraightLift_testWall
    (X : TopCat) (U : Opens X) (W : Opens U) (C : Set U) (R : ℝ) (hR : 0 < R)
    (e : ↥(strip R) ≃ₜ W)
    (hC : ∀ z : strip R, (e z).val ∈ C ↔ z.val.1 ∈ Icc (-(R/4)) (R/4))
    (p : TopCat.I ⟶ TopCat.of W)
    (h₀ : (p 0).val ∉ C) (h₁ : (p 1).val ∉ C)
    (hLeft : (e.symm (p 0)).val = (-(R/2),0))
    (hRight : (e.symm (p 1)).val = (R/2,0)) :
    ∃ b : relativeSingularCohomology Rational (TopCat.of W)
      ((subspaceInclusion (TopCat.of U) (W : Set U)) ⁻¹' Cᶜ) 1,
      relativeHomologyEvaluation Rational (TopCat.of W)
        ((subspaceInclusion (TopCat.of U) (W : Set U)) ⁻¹' Cᶜ) 1 b
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle p h₀ h₁)) = 1 := by
  let f : TopCat.of W ⟶ TopCat.of ℝ := TopCat.ofHom ⟨fun z => (e.symm z).val.1,
    continuous_fst.comp (continuous_subtype_val.comp e.symm.continuous)⟩
  let A := (subspaceInclusion (TopCat.of U) (W : Set U)) ⁻¹' Cᶜ
  have hf : Set.MapsTo f A ({0} : Set ℝ)ᶜ := by
    intro y hy hz
    change (e.symm y).val.1 = 0 at hz
    have h := (hC (e.symm y)).mpr (by
      rw [hz]
      exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩)
    rw [e.apply_symm_apply] at h
    exact hy h
  obtain ⟨b,hb⟩ := exists_coordinateWall_pullback_evaluation f hf
  refine ⟨relativeSingularCohomologyMap Rational f hf 1 b,hb p h₀ h₁ ?_ ?_⟩
  · change (e.symm (p 0)).val.1 < 0
    rw [hLeft]
    exact neg_lt_zero.mpr (half_pos hR)
  · change 0 < (e.symm (p 1)).val.1
    rw [hRight]
    exact half_pos hR

/-- A compact support in the carrying open fits into a thinner closed
horizontal band on the crossing strip. The intersection of that band
with the transverse cut is compact. -/
theorem exists_compactSupport_horizontalBand
    (X : TopCat) [T2Space X] (U : Opens X) (W : Opens U) (C : Set U)
    (P : OpenPartialHomeomorph (ℝ × ℝ) X) (R : ℝ) (hR : 0 < R)
    (hBox : square R ⊆ P.source) (e : ↥(strip R) ≃ₜ W)
    (hSect : ∀ z ∈ square R, P z ∈ U ↔ z.2 ∈ Ioo (-(R/2)) (R/2))
    (he : ∀ z : strip R, (e z).val.val = P z.val)
    (hC : ∀ z : strip R, (e z).val ∈ C ↔ z.val.1 ∈ Icc (-(R/4)) (R/4))
    (K : Compacts U) :
    ∃ v : ℝ, 0 ≤ v ∧ v < R/2 ∧
      let L : Set W := {x | |(e.symm x).val.2| ≤ v}
      IsClosed L ∧ (fun x : W => x.val) ⁻¹' (K : Set U) ⊆ L ∧
      IsCompact (L ∩ (fun x : W => x.val) ⁻¹' C) := by
  let B := P '' square R
  let K₀ : Set X := (Subtype.val : U → X) '' (K : Set U)
  let I := K₀ ∩ B
  have hB : IsCompact B := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (P.continuousOn.mono hBox)
  have hI : IsCompact I := (K.isCompact.image continuous_subtype_val).inter_right hB.isClosed
  have hT : B ⊆ P.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact P.map_source (hBox hz)
  let J := P.symm '' I
  have hJ : IsCompact J := hI.image_of_continuousOn
    (P.continuousOn_invFun.mono (Set.inter_subset_right.trans hT))
  have hWidth (z : ℝ × ℝ) (hz : z ∈ J) : |z.2| < R/2 := by
    obtain ⟨x,⟨hxK,hxB⟩,rfl⟩ := hz
    obtain ⟨y,hy,hyEq⟩ := hxB
    have hyU : P y ∈ U := by
      obtain ⟨w,_,hw⟩ := hxK
      rw [hyEq, ← hw]
      exact w.property
    rw [← hyEq,P.left_inv (hBox hy)]
    exact abs_lt.mpr ((hSect y hy).mp hyU)
  have hBound : ∃ v : ℝ, 0 ≤ v ∧ v < R/2 ∧ ∀ z ∈ J, |z.2| ≤ v := by
    by_cases h : J.Nonempty
    · obtain ⟨z,hz,hzMax⟩ := hJ.exists_isMaxOn h continuous_snd.abs.continuousOn
      exact ⟨|z.2|,abs_nonneg _,hWidth z hz,fun y hy => hzMax hy⟩
    · exact ⟨0,le_rfl,half_pos hR,fun z hz => False.elim (h ⟨z,hz⟩)⟩
  obtain ⟨v,hv,hvR,hBoundV⟩ := hBound
  let L : Set W := {x | |(e.symm x).val.2| ≤ v}
  have hcoord : Continuous (fun x : W => |(e.symm x).val.2|) :=
    (continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)).abs
  refine ⟨v,hv,hvR,isClosed_Iic.preimage hcoord,?_,?_⟩
  · intro x hx
    let z := e.symm x
    have hBz : z.val ∈ square R :=
      ⟨⟨z.property.1.1.le,z.property.1.2.le⟩,
        ⟨(neg_le_neg (half_lt_self hR).le).trans z.property.2.1.le,
          z.property.2.2.le.trans (half_lt_self hR).le⟩⟩
    have heq : x.val.val = P z.val := by
      have h := he z
      rw [show e z = x from e.apply_symm_apply x] at h
      exact h
    have hxJ : z.val ∈ J := ⟨x.val.val,⟨⟨x.val,hx,rfl⟩,⟨z.val,hBz,heq.symm⟩⟩,
      (congrArg P.symm heq).trans (P.left_inv (hBox hBz))⟩
    exact hBoundV z.val hxJ
  · let D := Icc (-(R/4)) (R/4) ×ˢ Icc (-v) v
    have hDS : D ⊆ strip R := by
      rintro x ⟨hx,hy⟩
      have hq : R/4 < R := by linarith
      exact ⟨⟨(neg_lt_neg hq).trans_le hx.1,hx.2.trans_lt hq⟩,
        ⟨(neg_lt_neg hvR).trans_le hy.1,hy.2.trans_lt hvR⟩⟩
    let f (z : D) : W := e ⟨z.val,hDS z.property⟩
    have hF : Continuous f := e.continuous.comp (continuous_subtype_val.subtype_mk _)
    have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have heq : Set.range f = L ∩ (fun x : W => x.val) ⁻¹' C := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        change |(e.symm (e ⟨z.val,hDS z.property⟩)).val.2| ≤ v ∧
          (e ⟨z.val,hDS z.property⟩).val ∈ C
        rw [e.symm_apply_apply]
        exact ⟨abs_le.mpr z.property.2,(hC _).mpr z.property.1⟩
      · rintro ⟨hx,hx'⟩
        let z := e.symm x
        have hz' : (e z).val ∈ C := by rw [show e z = x from e.apply_symm_apply x]; exact hx'
        have hz : z.val ∈ D := ⟨(hC z).mp hz',abs_le.mp hx⟩
        exact ⟨⟨z.val,hz⟩,e.apply_symm_apply x⟩
    rw [← heq]
    exact isCompact_range hF

private theorem sidePath_to_coordinate
    {X : TopCat.{0}} {U : Opens X} {W : Opens U} {R v : ℝ}
    (e : ↥(strip R) ≃ₜ W)
    (D : Set (ℝ × ℝ)) (hD : Convex ℝ D) (hDS : D ⊆ strip R)
    (hDv : ∀ z ∈ D, v < |z.2|)
    (x : {x : W // v < |(e.symm x).val.2|})
    (hx : (e.symm x.val).val ∈ D) (y : D) :
    ∃ p : TopCat.I ⟶ TopCat.of {x : W // v < |(e.symm x).val.2|},
      p 0 = x ∧ (p 1).val = e ⟨y.val,hDS y.property⟩ := by
  let path := (hD.isPathConnected ⟨y.val,y.property⟩).joinedIn _ hx y.val y.property
  let f : TopCat.I ⟶ TopCat.of {x : W // v < |(e.symm x).val.2|} := TopCat.ofHom
    ⟨fun t => ⟨e ⟨path.somePath t.down,hDS (path.somePath_mem t.down)⟩,by
      rw [e.symm_apply_apply]
      exact hDv _ (path.somePath_mem t.down)⟩,by
      apply Continuous.subtype_mk
      exact e.continuous.comp ((path.somePath.continuous.comp continuous_uliftDown).subtype_mk _)⟩
  refine ⟨f,Subtype.ext ?_,?_⟩
  · change e ⟨path.somePath 0,_⟩ = x.val
    exact (congrArg e (Subtype.ext path.somePath.source)).trans (e.apply_symm_apply x.val)
  · change e ⟨path.somePath 1,_⟩ = _
    exact congrArg e (Subtype.ext path.somePath.target)

/-- A test path along the vertical axis of the strip joins the two
complementary sides of the thinner horizontal band. -/
theorem exists_horizontalBand_verticalTestPath
    (X : TopCat.{0}) (U : Opens X) (W : Opens U) (R v : ℝ) (hR : 0 < R)
    (hv : 0 ≤ v) (hvR : v < R/2) (e : ↥(strip R) ≃ₜ W) :
    let A : Set W := {x | v < |(e.symm x).val.2|}
    ∃ (p : TopCat.I ⟶ TopCat.of W),
      (e.symm (p 0)).val = (0,-((v+R/2)/2)) ∧
      (e.symm (p 1)).val = (0,(v+R/2)/2) ∧
      ∀ x : A, ∃ q : TopCat.I ⟶ TopCat.of A,
        q 0 = x ∧ ((q 1).val = p 0 ∨ (q 1).val = p 1) := by
  let w := R/2
  let h := (v+w)/2
  have hvh : v < h := by dsimp [h,w]; linarith
  have hhw : h < w := by dsimp [h,w]; linarith
  have hh : 0 < h := hv.trans_lt hvh
  have hw : 0 < w := half_pos hR
  let r := coordinateIntervalPath (-h) h
  let g (t : TopCat.I) : ℝ × ℝ := (0,r t)
  have hg (t : TopCat.I) : g t ∈ strip R := by
    have hval : r t ∈ Icc (-h) h := by
      change -h ≤ (h - -h)*t.down.val + -h ∧ (h - -h)*t.down.val + -h ≤ h
      have hn : 0 ≤ h - -h := by linarith
      exact ⟨le_add_of_nonneg_left (mul_nonneg hn t.down.property.1),by
        have he := mul_le_mul_of_nonneg_left t.down.property.2 hn
        linarith⟩
    exact ⟨⟨neg_lt_zero.mpr hR,hR⟩,⟨(neg_lt_neg hhw).trans_le hval.1,hval.2.trans_lt hhw⟩⟩
  let p : TopCat.I ⟶ TopCat.of W := TopCat.ofHom
    ⟨fun t => e ⟨g t,hg t⟩,e.continuous.comp ((continuous_const.prodMk r.hom.continuous).subtype_mk _)⟩
  have hP₀ : (e.symm (p 0)).val = (0,-h) := by
    change (e.symm (e ⟨g 0,hg 0⟩)).val = _
    rw [e.symm_apply_apply]
    exact Prod.ext rfl (coordinateIntervalPath_zero (-h) h)
  have hP₁ : (e.symm (p 1)).val = (0,h) := by
    change (e.symm (e ⟨g 1,hg 1⟩)).val = _
    rw [e.symm_apply_apply]
    exact Prod.ext rfl (coordinateIntervalPath_one (-h) h)
  refine ⟨p,hP₀,hP₁,?_⟩
  let A : Set W := {x | v < |(e.symm x).val.2|}
  intro x
  let z := e.symm x.val
  have hside : z.val.2 < -v ∨ v < z.val.2 := by
    have hx : v < |z.val.2| := x.property
    by_contra h
    push_neg at h
    exact (not_le.mpr hx) (abs_le.mpr ⟨h.1,h.2⟩)
  rcases hside with hneg | hpos
  · let D := Ioo (-R) R ×ˢ Ioo (-w) (-v)
    have hD : Convex ℝ D := (convex_Ioo (-R) R).prod (convex_Ioo (-w) (-v))
    have hDS : D ⊆ strip R := fun x hx => ⟨hx.1,⟨hx.2.1,hx.2.2.trans
      ((neg_nonpos.mpr hv).trans_lt hw)⟩⟩
    have hDv (x : ℝ × ℝ) (hx : x ∈ D) : v < |x.2| := by
      have hneg := hx.2.2.trans_le (neg_nonpos.mpr hv)
      rw [abs_of_neg hneg]
      linarith [hx.2.2]
    let y : D := ⟨(0,-h),⟨⟨neg_lt_zero.mpr hR,hR⟩,⟨neg_lt_neg hhw,neg_lt_neg hvh⟩⟩⟩
    obtain ⟨q,hq,hq₁⟩ := sidePath_to_coordinate e D hD hDS hDv x
      ⟨z.property.1,⟨z.property.2.1,hneg⟩⟩ y
    have hy : e ⟨y.val,hDS y.property⟩ = p 0 := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Subtype.ext hP₀.symm
    exact ⟨q,hq,Or.inl (hq₁.trans hy)⟩
  · let D := Ioo (-R) R ×ˢ Ioo v w
    have hD : Convex ℝ D := (convex_Ioo (-R) R).prod (convex_Ioo v w)
    have hDS : D ⊆ strip R := fun x hx => ⟨hx.1,⟨(neg_lt_zero.mpr hw).trans_le
      (hv.trans hx.2.1.le),hx.2.2⟩⟩
    have hDv (x : ℝ × ℝ) (hx : x ∈ D) : v < |x.2| := by
      rw [abs_of_pos (hv.trans_lt hx.2.1)]
      exact hx.2.1
    let y : D := ⟨(0,h),⟨⟨neg_lt_zero.mpr hR,hR⟩,⟨hvh,hhw⟩⟩⟩
    obtain ⟨q,hq,hq₁⟩ := sidePath_to_coordinate e D hD hDS hDv x
      ⟨z.property.1,⟨hpos,z.property.2.2⟩⟩ y
    have hy : e ⟨y.val,hDS y.property⟩ = p 1 := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Subtype.ext hP₁.symm
    exact ⟨q,hq,Or.inr (hq₁.trans hy)⟩

#print axioms exists_clippedStraightLift_testWall
#print axioms exists_compactSupport_horizontalBand
#print axioms exists_horizontalBand_verticalTestPath

end

end MumfordUpstream
