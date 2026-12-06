import MumfordUpstream.CompactInteriorOrthogonality
import MumfordUpstream.CubicWitnessInteriorOriginalLift
import MumfordUpstream.CurveCupHodge
import MumfordUpstream.ProjectiveBettiPure
import MumfordUpstream.BirationalPushPull
import MumfordUpstream.GaussianWeierstrassResolvedTransfer
import MumfordUpstream.ProjectiveCommonMarkedResolution
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph

/-! The ordinary restriction of a smooth projective fourfold is dual
to the actual compact-support extension from its open subvariety. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open MumfordUpstream (compactSupportOpenExtension_forget_restrict)
open MumfordUpstream.CompactInteriorOrthogonality
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CupPurity.CM.Abelian
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev pt := schemeComplexPointsFunctor.obj
private abbrev pmap {X Y : CS} (j : X ⟶ Y) := schemeComplexPointsFunctor.map j
private abbrev res {X Y : CS} (j : X ⟶ Y) (n : ℕ) := (Functor.singularCohomologyPullback Q (pmap j) n).hom

variable {U : CS} (W : Variety) (j : U ⟶ W.toOver) [IsOpenImmersion j.left]

private def analyticOpen : Opens W.analyticSpace :=
  ⟨range (pmap j), (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isOpen_range⟩

private def analyticOpenEquiv : pt U ≃ₜ analyticOpen W j :=
  (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isEmbedding.toHomeomorph

private theorem openExtension_restrict {X Y : TopCat.{0}} [T2Space X]
    (O : Opens X) (e : Y ≃ₜ O) (g : Y ⟶ X)
    (he : (TopCat.isoOfHomeo e).hom ≫ O.inclusion' = g) (n : ℕ) :
    ((compactSupportedCohomologyHomeomorphIso Q (X := TopCat.of O) (Y := Y) e.symm n).hom ≫
      compactSupportOpenExtension O n ≫ compactSupportedCohomologyForget Q X n) ≫
        Functor.singularCohomologyPullback Q g n = compactSupportedCohomologyForget Q Y n := by
  let E : Y ≅ TopCat.of O := TopCat.isoOfHomeo e
  let i : TopCat.of O ⟶ X := O.inclusion'
  let a := compactSupportedCohomologyHomeomorphIso Q (X := TopCat.of O) (Y := Y) e.symm n
  let k := compactSupportedCohomologyForget Q X n
  let b := compactSupportOpenExtension (X := X) O n
  let p := Functor.singularCohomologyPullback Q E.hom n
  let r := Functor.singularCohomologyPullback Q i n
  have h : b ≫ k ≫ r = compactSupportedCohomologyForget Q (TopCat.of O) n :=
    compactSupportOpenExtension_forget_restrict O n
  have hf : Functor.singularCohomologyPullback Q g n = r ≫ p := by
    rw [← he,Functor.singularCohomologyPullback_comp]
  have hInv :
      a.hom ≫ compactSupportedCohomologyForget Q (TopCat.of O) n =
        compactSupportedCohomologyForget Q Y n ≫ Functor.singularCohomologyPullback Q E.inv n :=
    compactSupportedCohomologyHomeomorphIso_forget Q (X := TopCat.of O) (Y := Y) e.symm n
  have hz : Functor.singularCohomologyPullback Q E.inv n ≫ p = 𝟙 _ := by
    dsimp only [p]
    rw [← Functor.singularCohomologyPullback_comp,E.hom_inv_id,Functor.singularCohomologyPullback_id]
  change (a.hom ≫ b ≫ k) ≫ Functor.singularCohomologyPullback Q g n = _
  rw [hf]
  calc
    _ = a.hom ≫ (b ≫ k ≫ r) ≫ p := by simp only [Category.assoc]
    _ = (a.hom ≫ compactSupportedCohomologyForget Q (TopCat.of O) n) ≫ p := by rw [h,Category.assoc]
    _ = _ := by rw [hInv,Category.assoc,hz,Category.comp_id]

def projectiveOpenInteriorExtension (n : ℕ) :
    compactSupportedCohomology Q (pt U) n ⟶ Basic.singularCohomology Q (pt W.toOver) n :=
  let X := pt W.toOver
  let _ : T2Space X := inferInstanceAs (T2Space W.analyticSpace)
  (compactSupportedCohomologyHomeomorphIso Q (X := TopCat.of (analyticOpen W j)) (Y := pt U)
    (analyticOpenEquiv W j).symm n).hom ≫
    compactSupportOpenExtension (X := X) (analyticOpen W j) n ≫ compactSupportedCohomologyForget Q X n

theorem projectiveOpenInteriorExtension_restrict (n : ℕ) :
    projectiveOpenInteriorExtension W j n ≫ Functor.singularCohomologyPullback Q (pmap j) n =
      compactSupportedCohomologyForget Q (pt U) n := by
  let X := pt W.toOver
  let : T2Space X := inferInstanceAs (T2Space W.analyticSpace)
  let A := analyticOpen W j
  let e := analyticOpenEquiv W j
  exact openExtension_restrict (X := X) (Y := pt U) A e (pmap j) (by ext x; rfl) n

theorem projectiveOpenInteriorExtension_orthogonal (hW : W.complexDimension = 4)
    (x : W.rationalCohomology 4) :
    res j 4 x = 0 ↔ ∀ y ∈ (projectiveOpenInteriorExtension W j 4).hom.range,
      pairingLinear W 4 4 (by rw [hW]) x y = 0 := by
  let X := pt W.toOver
  let O := analyticOpen W j
  let e := analyticOpenEquiv W j
  let E : pt U ≅ TopCat.of O := TopCat.isoOfHomeo e
  let : T2Space X := inferInstanceAs (T2Space W.analyticSpace)
  let A := compactSupportedCohomologyHomeomorphIso Q (X := TopCat.of O) (Y := pt U) e.symm 4
  let i : TopCat.of O ⟶ X := Opens.inclusion' (X := X) O
  have he : E.hom ≫ i = pmap j := by ext z; rfl
  have hrest : res j 4 x = 0 ↔ (Functor.singularCohomologyPullback Q i 4) x = 0 := by
    let p := Functor.singularCohomologyPullback Q E.hom 4
    let F := Functor.singularCohomologyFunctor Q 4
    let : IsIso p := inferInstanceAs (IsIso (F.map E.hom.op))
    change Functor.singularCohomologyPullback Q (pmap j) 4 x = 0 ↔ _
    rw [← he,Functor.singularCohomologyPullback_comp,ConcreteCategory.comp_apply]
    exact ⟨fun hz => (ConcreteCategory.bijective_of_isIso p).injective (hz.trans (map_zero p.hom).symm),
      fun hz => by rw [hz,map_zero]⟩
  have hRange : (projectiveOpenInteriorExtension W j 4).hom.range =
      (interiorExtension (M := W.analyticSpace) O 4).hom.range := by
    apply le_antisymm
    · rintro y ⟨z,rfl⟩
      exact ⟨A.hom z,rfl⟩
    · rintro y ⟨z,rfl⟩
      refine ⟨A.inv z,?_⟩
      change interiorExtension O 4 (A.hom (A.inv z)) = _
      rw [A.inv_hom_id_apply]
  rw [hrest,hRange]
  refine (restrict_eq_zero_iff_orthogonal_interior W.complexDimension O 4 4 (by rw [hW]) x).trans ?_
  have hPair (a b : W.rationalCohomology 4) :
      compactPairing W.complexDimension 4 4 (by rw [hW]) a b =
        pairingLinear W 4 4 (by rw [hW]) a b := by
    change pairing W 4 4 _ b a = pairing W 4 4 _ a b
    have h := pairing_middle_graded_comm W 4 (by rw [hW]) b a
    norm_num at h
    exact h
  simp only [hPair]
  rfl

omit [IsOpenImmersion j.left] in
theorem projectiveMiddlePairing_symmetric_nondegenerate (hW : W.complexDimension = 4) :
    let B : LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])
    LinearMap.BilinForm.IsSymm B ∧ LinearMap.BilinForm.Nondegenerate B := by
  intro B
  have hs (a b : W.rationalCohomology 4) : B a b = B b a := by
    change pairing W 4 4 _ a b = pairing W 4 4 _ b a
    have h := pairing_middle_graded_comm W 4 (by rw [hW]) a b
    norm_num at h
    exact h
  have hn (a : W.rationalCohomology 4) (ha : ∀ b, B a b = 0) : a = 0 := by
    apply eq_of_pairing_eq W 4 4 (by rw [hW])
    intro b
    change B a b = B 0 b
    rw [ha b,map_zero,LinearMap.zero_apply]
  exact ⟨⟨hs⟩,hn,fun a ha => hn a fun b => (hs a b).trans (ha b)⟩

omit [IsOpenImmersion j.left] in
theorem projectiveMiddlePairing_involution_adjoint (hW : W.complexDimension = 4)
    (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 _) (a b : W.rationalCohomology 4) :
    pairingLinear W 4 4 (by rw [hW]) (res d 4 a) b =
      pairingLinear W 4 4 (by rw [hW]) a (res d 4 b) := by
  let : IsIntegral W.toOver.left := W.property
  let g : Scheme := W.toOver.left
  have hd' : d.left ≫ d.left = 𝟙 g := congrArg Over.Hom.left hd
  let : IsIso d.left := ⟨d.left,hd',hd'⟩
  let : IsOpenImmersion d.left := inferInstance
  let B := pairingLinear W 4 4 (by rw [hW])
  have hpb : IsPullback (𝟙 g) (𝟙 g) d.left d.left :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  obtain ⟨hη,hDegree⟩ := genericPoint_residueDegree_one_of_markedPullback
    (𝟙 W.toOver) d d hpb
  have hDeg : d.left.residueDegree (genericPoint W.carrier) = 1 := hDegree
  have hp : IsProper d.left := inferInstance
  have hInv (x : W.rationalCohomology 4) : res d 4 (res d 4 x) = x := by
    have hh := Functor.singularCohomologyPullback_comp Q (pmap d) (pmap d) 4
    have hf := schemeComplexPointsFunctor.map_comp d d
    rw [hd,schemeComplexPointsFunctor.map_id] at hf
    rw [← hf,Functor.singularCohomologyPullback_id] at hh
    exact (ConcreteCategory.congr_hom hh x).symm
  have hPush : pushforward d 4 4 4 (by rw [hW]) (by rw [hW]) a = res d 4 a := by
    conv_lhs => rw [← hInv a]
    change pushforward d 4 4 4 _ _ (pullback d 4 (res d 4 a)) = _
    rw [pushforward_pullback_of_genericPoint d hp hη 4 4 (by rw [hW]) (by rw [hW]),
      hDeg,Nat.cast_one,one_smul]
  change B (res d 4 a) b = B a (res d 4 b)
  rw [← hPush]
  exact pairing_pushforward d 4 4 4 (by rw [hW]) (by rw [hW]) a b

#print axioms projectiveOpenInteriorExtension_restrict
#print axioms projectiveOpenInteriorExtension_orthogonal
#print axioms projectiveMiddlePairing_symmetric_nondegenerate
#print axioms projectiveMiddlePairing_involution_adjoint

end
end Mumford.Betti
