import MumfordUpstream.AdjacentIntervalReplacement
import MumfordUpstream.PolarCircleIntersection
import MumfordUpstream.PolarBoxTransverseJump

/-! An adjacent interval difference with one circular crossing pairs
with the original native compact Poincaré class by that crossing. -/

namespace MumfordUpstream

open CategoryTheory Set Metric TopologicalSpace
open Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.LocalHomology
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev square (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R
private abbrev strip (R : ℝ) := Ioo (-R) R ×ˢ Ioo (-(R/2)) (R/2)

private theorem square_mono {R S : ℝ} (h : R ≤ S) : square R ⊆ square S := by
  rintro z ⟨h₀,h₁⟩
  exact ⟨Set.Icc_subset_Icc (neg_le_neg h) h h₀,Set.Icc_subset_Icc (neg_le_neg h) h h₁⟩

/-- A single transverse crossing computes the ambient intersection
of the two original rational interval classes. The assumptions
describe the actual branch disk and which arc meets the first pair
of lifts. The compact support and the singular representative of the
second class are constructed in the proof. -/
theorem compactCurveIntervalDifference_oneCrossing_pairing
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 M]
    (a c b e : TopCat.I ⟶ TopCat.of M)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : e 0 = b 0) (k₁ : e 1 = b 1)
    (P : OpenPartialHomeomorph (ℝ × ℝ) M) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hBox₀ : square R₀ ⊆ P.source)
    (hSrc : 0 ∈ (planeCoordinates.toOpenPartialHomeomorph.trans P).source)
    (hOrient : (openPartialLocalHomologyIsoTo
        (X := TopCat.of TransverseSquareOrientation.RealPlane) (Y := TopCat.of M)
        (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) hSrc rfl 2).hom
        (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun n => ↥(localSingularHomology (TopCat.of M) (P 0) n))
          (congrArg (2 * ·) hd)) (complexCanonicalLocalClass (p := d) (P 0)))
    (hAxis : ∀ z ∈ square R₀, P z ∈ range a → z.2 = 0)
    (hAvoid : ∀ w : TopCat.I, c w ∉ P '' square R₀)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (hτMono : StrictMono τ)
    (hForward : ∀ v ∈ Icc (-R₀) R₀,
      ∃ hv : τ v ∈ Icc (0 : ℝ) 1, P (v,0) = a (ULift.up ⟨τ v,hv⟩))
    (hBackward : ∀ z ∈ square R₀, ∀ w : TopCat.I, P z = a w → w.down.val = τ z.1)
    {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r,M)) (hu : Function.Injective u)
    (q : ℂ) (hq₀ : q ≠ 0) (hq : ‖q‖ < r)
    (hPolar : ∀ z ∈ square R₀,
      ∃ hz : q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) ∈ ball (0 : ℂ) r,
        P z = u ⟨q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I),hz⟩)
    (θ ψ : ℝ) (hθ : θ < 0) (hψ : 0 < ψ) (hθπ : -Real.pi < θ) (hψπ : ψ < Real.pi)
    (b₀ e₀ : unitInterval) (r₀ r₁ g : TopCat.I ⟶ TopCat.of (ball (0 : ℂ) r))
    (hCut₀ : affineTimePath 0 b₀ ≫ b = r₀ ≫ TopCat.ofHom u)
    (hCut₁ : affineTimePath 0 e₀ ≫ e = r₁ ≫ TopCat.ofHom u)
    (hRad : r₁ 0 = r₀ 0) (hArc₀ : g 0 = r₀ 1) (hArc₁ : g 1 = r₁ 1)
    (hArc : g ≫ TopCat.ofHom u = branchDiskCircleArc (X := TopCat.of M) u q hq θ ψ)
    (hSep : Disjoint (range a ∪ range c)
      (range (affineTimePath b₀ 1 ≫ b) ∪ range (affineTimePath e₀ 1 ≫ e)))
    (hMeet : ∀ w : TopCat.I, branchDiskCircleArc (X := TopCat.of M) u q hq θ ψ w ∈ range a ∪ range c →
      branchDiskCircleArc (X := TopCat.of M) u q hq θ ψ w = P 0) :
    Evaluation.singularEvaluation Q (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality d (M := M) 1 1
        (congrArg (2 * ·) hd).symm).inv
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁)))
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) b e k₀ k₁)) =
      (polarBoxOrientationScale : ℚ) := by
  subst d
  let X := TopCat.of M
  let S : Set M := range a ∪ range c
  let p := affineTimePath e₀ 1 ≫ e
  let q' := affineTimePath b₀ 1 ≫ b
  let A := branchDiskCircleArc (X := TopCat.of M) u q hq θ ψ
  let T : Set M := range q' ∪ range p
  let F : Set M := T ∪ range A
  have : CompactSpace TopCat.I := inferInstanceAs (CompactSpace (ULift unitInterval))
  have hT : IsClosed T := ((isCompact_range q'.hom.continuous).union
    (isCompact_range p.hom.continuous)).isClosed
  have hF : IsClosed F := hT.union (isCompact_range A.hom.continuous).isClosed
  have hCenter : P 0 ∈ S := by
    obtain ⟨h,he⟩ := hForward 0 ⟨neg_nonpos.mpr hR₀.le,hR₀.le⟩
    exact Or.inl ⟨_,he.symm⟩
  have hNotT : P 0 ∉ T := fun h => Set.disjoint_left.mp hSep hCenter h
  have hP₀ : (0 : ℝ × ℝ) ∈ P.source :=
    hBox₀ ⟨⟨neg_nonpos.mpr hR₀.le,hR₀.le⟩,⟨neg_nonpos.mpr hR₀.le,hR₀.le⟩⟩
  let upper := min R₀ (min (-θ) ψ)
  have hUpper : 0 < upper := lt_min hR₀ (lt_min (neg_pos.mpr hθ) hψ)
  obtain ⟨R',hR',_⟩ := exists_disjoint_crossing_squares (fun _ : Unit => P) (fun _ => hP₀)
    (fun j k _ => Subsingleton.elim j k) (fun _ => upper) (fun _ => hUpper)
    (fun _ => T) (fun _ => hT) (fun _ => hNotT)
  let R := R' ()
  obtain ⟨hR,hRU,hBox,hAvoidT⟩ := hR' ()
  have hRR : R ≤ R₀ := hRU.trans (min_le_left _ _)
  have hSub := square_mono hRR
  have hθR : θ ≤ -(R/2) := by
    have h := hRU.trans ((min_le_right R₀ _).trans (min_le_left (-θ) ψ))
    linarith
  have hψR : R/2 ≤ ψ := by
    have h := hRU.trans ((min_le_right R₀ _).trans (min_le_right (-θ) ψ))
    linarith
  have hRπ : R/2 < Real.pi := hψR.trans_lt hψπ
  have hPolar' (z : ℝ × ℝ) (hz : z ∈ square R) := hPolar z (hSub hz)
  have hHor (z : ℝ × ℝ) (hz : z ∈ square R) (h : P z ∈ S) : z.2 = 0 := by
    rcases h with h | ⟨w,hw⟩
    · exact hAxis z (hSub hz) h
    · exact False.elim (hAvoid w ⟨z,hSub hz,hw.symm⟩)
  have hVert (z : ℝ × ℝ) (hz : z ∈ square R) (h : P z ∈ F) : z.1 = 0 := by
    rcases h with h | ⟨w,hw⟩
    · exact False.elim (Set.disjoint_left.mp hAvoidT ⟨z,hz,rfl⟩ h)
    · exact ((branchDiskCircleArc_polarCoordinates (X := X) u hu q hq₀ hq θ ψ P R
        hPolar' z hz w).mp hw.symm).1
  have hPair : Pairwise (fun i j : Unit => Disjoint (P '' square R) (P '' square R)) := by
    intro i j h
    exact False.elim (h (Subsingleton.elim i j))
  have hMeet' : S ∩ F ⊆ ⋃ _ : Unit, P '' (Ioo (-R) R ×ˢ Ioo (-R) R) := by
    rintro x ⟨hx,hxT | ⟨w,rfl⟩⟩
    · exact False.elim (Set.disjoint_left.mp hSep hx hxT)
    · refine Set.mem_iUnion.mpr ⟨(),0,⟨⟨neg_lt_zero.mpr hR,hR⟩,⟨neg_lt_zero.mpr hR,hR⟩⟩,?_⟩
      exact (hMeet w hx).symm
  obtain ⟨U,hU,hSectU,hUF⟩ := exists_crossing_carrier_avoiding_path_support
    (fun _ : Unit => P) (fun _ => R) (fun _ => R/2) (fun _ => half_pos hR)
    (fun _ => half_lt_self hR) (fun _ => hBox) hPair S F hF
    (fun _ => hHor) (fun _ => hVert) hMeet'
  let i := subspaceInclusion X (U : Set M)
  let aU : TopCat.I ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun t => ⟨a t,hU (Or.inl (mem_range_self t))⟩,a.hom.continuous.subtype_mk _⟩
  let cU : TopCat.I ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun t => ⟨c t,hU (Or.inr (mem_range_self t))⟩,c.hom.continuous.subtype_mk _⟩
  have h₀U : cU 0 = aU 0 := Subtype.ext h₀
  have h₁U : cU 1 = aU 1 := Subtype.ext h₁
  let zU := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀U h₁U)
  obtain ⟨K,α,hα,_⟩ := complexCurvePoincareDual_has_compact_stage 1 (M := U) rfl zU
  obtain ⟨W,f,v,hf,hv,hvR,hK,hEval⟩ :=
    exists_polarBox_commonStage_upwardJump 1 rfl U K α aU cU h₀U h₁U hα P R hR hBox hSrc hOrient
      (hSectU ()) (fun w hw => hAvoid w (Set.image_mono hSub hw))
      τ hτ hτMono (fun w hw => hForward w (Set.Icc_subset_Icc (neg_le_neg hRR) hRR hw))
      (fun z hz => hBackward z (hSub hz))
  let L := CompactSupportExcision.openSupportImage (X := X) U K
  let αM := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv α
  have hLU : (L : Set M) ⊆ U := CompactSupportExcision.openSupportImage_subset (X := X) U K
  have hNoTail (y : M) (hy : y ∈ T) : y ∉ (L : Set M) := by
    intro h
    obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp (hUF ⟨hLU h,Or.inl hy⟩)
    have hx : z.1 = 0 := hz.1
    have hzBox : z ∈ square R :=
      ⟨by rw [hx]; exact ⟨neg_nonpos.mpr hR.le,hR.le⟩,
        ⟨(neg_le_neg (half_lt_self hR).le).trans hz.2.1.le,hz.2.2.le.trans (half_lt_self hR).le⟩⟩
    exact Set.disjoint_left.mp hAvoidT ⟨z,hzBox,rfl⟩ hy
  have hCov (w : TopCat.I) (h : A w ∈ U) : ∃ z : strip R, P z.val = A w := by
    obtain ⟨j,z,hz,he⟩ := Set.mem_iUnion.mp (hUF ⟨h,Or.inr (mem_range_self w)⟩)
    have hz₀ : z.1 = 0 := hz.1
    exact ⟨⟨z,⟨by rw [hz₀]; exact ⟨neg_lt_zero.mpr hR,hR⟩,hz.2⟩⟩,he⟩
  have hBand (x : W) (h : x.val ∈ (K : Set U)) : |(f.symm x).val.2| ≤ v := by
    by_contra hx
    exact hK hx h
  have hAngle := circleArc_support_in_angularBand X u hu q hq₀ hq P R hR hRπ hPolar'
    U W f hf K v hBand θ ψ (hθ.trans hψ).le hθπ hψπ hCov
  have hA₀ : A 0 ∉ (L : Set M) := by
    intro h
    have hh := (abs_le.mp (hAngle 0 h)).1
    rw [coordinateIntervalPath_zero] at hh
    linarith
  have hA₁ : A 1 ∉ (L : Set M) := by
    intro h
    have hh := (abs_le.mp (hAngle 1 h)).2
    rw [coordinateIntervalPath_one] at hh
    linarith
  have hJump := compactSupportOpenStage_circleArc_eval X u q hq P R hR hPolar' U W f hf K α
    v hv hvR θ ψ hθR hψR _ hK hAngle hEval hA₀ hA₁
  let : ContractibleSpace (ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).contractibleSpace ⟨0,mem_ball_self hr⟩
  have hTailP (w : TopCat.I) : p w ∈ (L : Set M)ᶜ :=
    hNoTail _ (Or.inr (mem_range_self w))
  have hTailQ (w : TopCat.I) : q' w ∈ (L : Set M)ᶜ :=
    hNoTail _ (Or.inl (mem_range_self w))
  let evalM := Evaluation.singularEvaluation Q X 1 (relativeCohomologyInclusion Q X (L : Set M)ᶜ 1 αM)
  have hAbs : evalM
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) b e k₀ k₁)) =
        (polarBoxOrientationScale : ℚ) :=
    (relativeEvaluation_periodPathsDifference_initial_arc (X := X) (TopCat.ofHom u)
      b e k₀ k₁ b₀ e₀ r₀ r₁ g hCut₀ hCut₁ hRad hArc₀ hArc₁ A hArc (L : Set M)ᶜ αM
      hTailP hTailQ hA₀ hA₁).trans hJump
  have hDual := compactCurvePoincareDual_openStage 1 rfl U zU K α hα
  have hPush : singularHomologyPushforward (R := ℚ) i 1 zU =
    ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) := by
    change singularHomologyPushforward (R := ℚ) i 1
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀U h₁U)) = _
    rw [singularHomologyPushforward_class]
    apply congrArg (ChainRepresentatives.chainClass _ 1)
    apply Subtype.ext
    change (singularScalarChainMap (R := ℚ) i).f 1
      (periodEdge (R := ℚ) cU-periodEdge (R := ℚ) aU) = periodEdge (R := ℚ) c-periodEdge (R := ℚ) a
    rw [map_sub,periodEdge_pushforward,periodEdge_pushforward]
    rfl
  change relativeCohomologyInclusion Q X (L : Set M)ᶜ 1 αM =
    (Manifold.compactComplexManifoldPoincareDuality 1 (M := M) 1 1 rfl).inv
      (singularHomologyPushforward (R := ℚ) i 1 zU) at hDual
  rw [hPush] at hDual
  rw [← hDual]
  exact hAbs

#print axioms compactCurveIntervalDifference_oneCrossing_pairing

end

end MumfordUpstream
