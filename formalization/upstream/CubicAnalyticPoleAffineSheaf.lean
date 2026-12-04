import MumfordUpstream.CubicAnalyticPoleScalarFrame
import MumfordUpstream.CubicAnalyticRelativeIntersectionCohomology
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.OpenRestriction
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.StandardFunctionSheaf
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.DomainCongr

/-! # The genuine analytic pole sheaf restricted to an affine chart -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set Topology Opposite
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology.Cech.TopCatRestrict
open CubicAnalyticRelativeCharts

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def affineChartMap (a : AmbientChartIndex) : TopCat.of AmbientModel ⟶ ambientTop :=
  TopCat.ofHom ⟨ambientChartParametrization a, (ambientChartParametrization_isOpenEmbedding a).continuous⟩

private theorem affineChartMap_isOpenEmbedding (a : AmbientChartIndex) :
    IsOpenEmbedding (affineChartMap a) := ambientChartParametrization_isOpenEmbedding a

private abbrev chartImage (a : AmbientChartIndex) (U : Opens AmbientModel) :=
  (affineChartMap_isOpenEmbedding a).functor.obj U

private theorem chartImage_chart (a : AmbientChartIndex) (U : Opens AmbientModel) :
    (chartImage a U : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source := by
  rw [ambientAnalyticChart_source]
  rintro _ ⟨x, _, rfl⟩
  exact mem_range_self x

private theorem chartPreimage_chartImage (a : AmbientChartIndex) (U : Opens AmbientModel) :
    chartPreimageOpen a (chartImage a U) = U := by
  ext x
  change (∃ y ∈ U, ambientChartParametrization a y = ambientChartParametrization a x) ↔ x ∈ U
  constructor
  · rintro ⟨y, hy, e⟩
    exact (ambientChartParametrization_isOpenEmbedding a).injective e ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

abbrev ambientPoleAdditiveSheaf (p k : ℕ) :=
  (sheafCompose (Opens.grothendieckTopology CompactAmbient) (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
    (ambientPoleForms p k ∅)

/-- Additive analytic pole sheaf in the actual affine coordinates. -/
abbrev affinePoleAdditiveSheaf (a : AmbientChartIndex) (p k : ℕ) :=
  (TopCat.Sheaf.restrict AddCommGrpCat.{0} (affineChartMap_isOpenEmbedding a)).obj
    (ambientPoleAdditiveSheaf p k)

private abbrev Fnc :=
  DivisorClass.Chern.Holomorphic.Sheaves.holomorphicFunctionSheaf AmbientModel AmbientModel

private abbrev underlyingPole (a : AmbientChartIndex) (p k : ℕ) (U : Opens AmbientModel) :=
  ambientPoleFormsOnOpen p k ∅ (chartImage a U)

private abbrev actualSection (a : AmbientChartIndex) (p k : ℕ) (U : Opens AmbientModel) :=
  ↥((affinePoleAdditiveSheaf a p k).obj.obj (op U))

private abbrev functionSection (U : Opens AmbientModel) := ↥(Fnc.obj.obj (op U))

private def unSheafify (a : AmbientChartIndex) (p k : ℕ) (U : Opens AmbientModel) :
    actualSection a p k U ≃+ underlyingPole a p k U :=
  (((ambientPoleUnderlyingIso p k ∅).symm.app (op (chartImage a U))).toLinearEquiv).toAddEquiv

private def functionCoordinate (a : AmbientChartIndex) (U : Opens AmbientModel) :
    Holomorphic.FunctionPure.holomorphicFunctions (chartPreimageOpen a (chartImage a U)) ≃+ functionSection U :=
  let h := chartPreimage_chartImage a U
  (Holomorphic.DomainCongr.holomorphicFunctionDomainCongr h).toAddEquiv.trans
    (Holomorphic.StandardFunctionSheaf.AnalyticLocal.holomorphicFunctionContMDiffEquiv AmbientModel U).toAddEquiv

private def affinePoleFrame (a : AmbientChartIndex) (p k : ℕ) (U : Opens AmbientModel) :
    actualSection a p k U ≃+ (FormFrameIndex p → functionSection U) :=
  (unSheafify a p k U).trans
    ((localPoleScalarEquiv a (chartImage a U) (chartImage_chart a U) p k).trans
      (AddEquiv.piCongrRight (fun _ => functionCoordinate a U)))

private abbrev restrictActual (a : AmbientChartIndex) (p k : ℕ) {U V : Opens AmbientModel} (h : V ≤ U) :=
  (affinePoleAdditiveSheaf a p k).obj.map (homOfLE h).op

private abbrev restrictFunction {U V : Opens AmbientModel} (h : V ≤ U) :=
  Fnc.obj.map (homOfLE h).op

private theorem restrictFunction_zero {U V : Opens AmbientModel} (h : V ≤ U) :
    restrictFunction h 0 = 0 := map_zero (restrictFunction h).hom

private theorem functionCoordinate_restrict (a : AmbientChartIndex)
    {U V : Opens AmbientModel} (h : V ≤ U)
    (s : Holomorphic.FunctionPure.holomorphicFunctions (chartPreimageOpen a (chartImage a U))) :
    functionCoordinate a V (Holomorphic.Restrictions.holomorphicFunctionRestrict
      (U := chartPreimageOpen a (chartImage a U)) (V := chartPreimageOpen a (chartImage a V))
      (fun _ hx => (leOfHom ((affineChartMap_isOpenEmbedding a).functor.map (homOfLE h))) hx) s) =
      restrictFunction h (functionCoordinate a U s) := by
  apply ContMDiffMap.ext
  intro x
  rfl

set_option maxHeartbeats 1550000 in
private theorem affinePoleFrame_restrict (a : AmbientChartIndex) (p k : ℕ)
    {U V : Opens AmbientModel} (h : V ≤ U) (s : actualSection a p k U) :
    affinePoleFrame a p k V (restrictActual a p k h s) =
      fun j => restrictFunction h (affinePoleFrame a p k U s j) := by
  let h' : chartImage a V ≤ chartImage a U := leOfHom ((affineChartMap_isOpenEmbedding a).functor.map (homOfLE h))
  have h₀ := congrArg (fun f : (ambientPoleForms p k ∅).obj.obj (op (chartImage a U)) ⟶
      (ambientPolePresheaf p k ∅).obj (op (chartImage a V)) => f s)
    ((ambientPoleUnderlyingIso p k ∅).inv.naturality (homOfLE h').op)
  funext j
  change functionCoordinate a V
    (localPoleScalarEquiv a (chartImage a V) (chartImage_chart a V) p k
      (unSheafify a p k V (restrictActual a p k h s)) j) = _
  change unSheafify a p k V (restrictActual a p k h s) =
    restrictPole p k h' (unSheafify a p k U s) at h₀
  rw [h₀]
  have hn := congrFun (localPoleScalarEquiv_restrict a (chartImage_chart a U) h' p k
    (unSheafify a p k U s)) j
  exact (congrArg (functionCoordinate a V) hn).trans
    (functionCoordinate_restrict a h (localPoleScalarEquiv a (chartImage a U)
      (chartImage_chart a U) p k (unSheafify a p k U s) j))

/-- Extraction of the given coordinate is a sheaf morphism. -/
def affinePoleFrameProjection (a : AmbientChartIndex) (p k : ℕ) (j : FormFrameIndex p) :
    affinePoleAdditiveSheaf a p k ⟶ Fnc :=
  ObjectProperty.homMk {
    app U := AddCommGrpCat.ofHom
      { toFun := fun s => affinePoleFrame a p k U.unop s j
        map_zero' := congrFun ((affinePoleFrame a p k U.unop).map_zero) j
        map_add' := fun x y => congrFun ((affinePoleFrame a p k U.unop).map_add x y) j }
    naturality := by
      intro U V f
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      exact congrFun (affinePoleFrame_restrict a p k (leOfHom f.unop) x) j }

private def scalarAxis (p : ℕ) (U : Opens AmbientModel) (j : FormFrameIndex p) :
    functionSection U →+ (FormFrameIndex p → functionSection U) where
  toFun f := Pi.single j f
  map_zero' := Pi.single_zero j
  map_add' _ _ := Pi.single_add j _ _

/-- Insertion in the given coordinate is a sheaf morphism. -/
def affinePoleFrameInclusion (a : AmbientChartIndex) (p k : ℕ) (j : FormFrameIndex p) :
    Fnc ⟶ affinePoleAdditiveSheaf a p k :=
  ObjectProperty.homMk {
    app U := AddCommGrpCat.ofHom ((affinePoleFrame a p k U.unop).symm.toAddMonoidHom.comp (scalarAxis p U.unop j))
    naturality := by
      intro U V f
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      let h := leOfHom f.unop
      apply (affinePoleFrame a p k V.unop).injective
      change (affinePoleFrame a p k V.unop) ((affinePoleFrame a p k V.unop).symm (Pi.single j (restrictFunction h x))) =
        affinePoleFrame a p k V.unop (restrictActual a p k h ((affinePoleFrame a p k U.unop).symm (Pi.single j x)))
      rw [AddEquiv.apply_symm_apply, affinePoleFrame_restrict, AddEquiv.apply_symm_apply]
      funext i
      by_cases e : i = j
      · subst i
        simp [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, restrictFunction_zero] }

set_option maxHeartbeats 1450000 in
theorem affinePoleFrame_total (a : AmbientChartIndex) (p k : ℕ) :
    (∑ j : FormFrameIndex p, affinePoleFrameProjection a p k j ≫ affinePoleFrameInclusion a p k j) =
      𝟙 (affinePoleAdditiveSheaf a p k) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  let e := affinePoleFrame a p k U.unop
  apply e.injective
  let P := sheafToPresheaf (Opens.grothendieckTopology AmbientModel) AddCommGrpCat.{0}
  let s (j : FormFrameIndex p) := affinePoleFrameProjection a p k j ≫ affinePoleFrameInclusion a p k j
  change e ((AddCommGrpCat.homAddEquiv ((P.map (∑ j, s j)).app U)) x) =
    e ((AddCommGrpCat.homAddEquiv ((P.map (𝟙 (affinePoleAdditiveSheaf a p k))).app U)) x)
  have hP := Functor.map_sum P s (Finset.univ : Finset (FormFrameIndex p))
  rw [hP, NatTrans.app_sum, map_sum AddCommGrpCat.homAddEquiv, AddMonoidHom.finsetSum_apply, P.map_id]
  change e (∑ j : FormFrameIndex p, e.symm (Pi.single j (e x j))) = e x
  rw [map_sum e]
  simp only [AddEquiv.apply_symm_apply]
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single, Function.update, Ne.symm hi]
  · intro h
    exact (h (Finset.mem_univ j)).elim

set_option maxHeartbeats 2000000 in
/-- Local cohomology of the genuine pole sheaf vanishes on each finite
intersection in the affine chart where the defining equation trivializes it. -/
theorem affinePoleIntersection_acyclic (b punctured : Bool) (i : Fin 5) (s : Finset (Fin 5)) (hi : i ∈ s)
    (p k n : ℕ) :
    let U := chartPreimageOpen (b, i) (relativeAmbientIntersection b punctured s)
    let R := TopCat.Sheaf.restrict AddCommGrpCat.{0} (Opens.isOpenEmbedding (X := TopCat.of AmbientModel) U)
    Subsingleton (Sheaf.H.{0} (R.obj (affinePoleAdditiveSheaf (b, i) p k)) (n + 1)) := by
  dsimp only
  let U := chartPreimageOpen (b, i) (relativeAmbientIntersection b punctured s)
  let R := TopCat.Sheaf.restrict AddCommGrpCat.{0} (Opens.isOpenEmbedding (X := TopCat.of AmbientModel) U)
  let H := Sheaf.functorH.{0} (Opens.grothendieckTopology U) (n + 1)
  letI : R.Additive := TopCat.Sheaf.restrict_additive (Opens.isOpenEmbedding (X := TopCat.of AmbientModel) U)
  letI : H.Additive := inferInstanceAs ((Sheaf.functorH.{0} (Opens.grothendieckTopology U) (n + 1)).Additive)
  have hfunctions : Subsingleton (H.obj (R.obj Fnc)) := by
    let e := H.mapIso (Holomorphic.OpenRestriction.Dolbeault.holomorphicFunctionSheaf_restrictIso
      (E := AmbientModel) (M := TopCat.of AmbientModel) U)
    letI : Subsingleton (H.obj (DivisorClass.Chern.Holomorphic.Sheaves.holomorphicFunctionSheaf AmbientModel U)) :=
      CubicAnalyticRelativeIntersectionCohomology.relativeModelIntersection_holomorphicFunctions_acyclic
        b punctured i s hi n
    exact (ConcreteCategory.bijective_of_isIso e.hom).injective.subsingleton
  change Subsingleton (H.obj (R.obj (affinePoleAdditiveSheaf (b, i) p k)))
  apply AddCommGrpCat.isZero_iff_subsingleton.mp
  apply (Limits.IsZero.iff_id_eq_zero _).mpr
  let G := R ⋙ H
  change 𝟙 (G.obj (affinePoleAdditiveSheaf (b, i) p k)) = 0
  rw [← G.map_id, ← affinePoleFrame_total, G.map_sum]
  have hz : Limits.IsZero (G.obj Fnc) := AddCommGrpCat.isZero_iff_subsingleton.mpr hfunctions
  apply Finset.sum_eq_zero
  intro j _
  rw [G.map_comp, hz.eq_of_tgt (G.map (affinePoleFrameProjection (b, i) p k j)) 0]
  simp

private def chartDomEmbedding (a : AmbientChartIndex) (W : Opens CompactAmbient) :
    TopCat.of (chartPreimageOpen a W) ⟶ (Opens.toTopCat ambientTop).obj W :=
  TopCat.ofHom ⟨(fun x => ⟨ambientChartParametrization a x.val, x.property⟩),
    ((ambientChartParametrization_isOpenEmbedding a).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem chartDomEmbedding_isOpenEmbedding (a : AmbientChartIndex) (W : Opens CompactAmbient) :
    IsOpenEmbedding (chartDomEmbedding a W) := by
  have e := ambientChartParametrization_isOpenEmbedding a
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (chartDomEmbedding a W).hom.continuous ?_ ?_
  · intro x y h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  · intro U hU
    have h : chartDomEmbedding a W '' U =
        Subtype.val ⁻¹' (ambientChartParametrization a '' (Subtype.val '' U)) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨x, hx, rfl⟩, he⟩
        exact ⟨x, hx, Subtype.ext he⟩
    rw [h]
    exact (e.isOpenMap _ ((chartPreimageOpen a W).isOpen.isOpenMap_subtype_val _ hU)).preimage continuous_subtype_val

private def chartDomHomeomorph (a : AmbientChartIndex) (W : Opens CompactAmbient)
    (hW : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source) :
    chartPreimageOpen a W ≃ₜ W := by
  have h : range (chartDomEmbedding a W) = univ := by
    ext z
    rw [ambientAnalyticChart_source] at hW
    obtain ⟨x, hx⟩ := hW z.property
    have hx' : x ∈ chartPreimageOpen a W := by change ambientChartParametrization a x ∈ W; exact hx ▸ z.property
    exact ⟨fun _ => trivial, fun _ => ⟨⟨x, hx'⟩, Subtype.ext hx⟩⟩
  exact ((chartDomEmbedding_isOpenEmbedding a W).isEmbedding.toHomeomorph).trans
    ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ W))

abbrev restrictedAmbientPole (p k : ℕ) (W : Opens CompactAmbient) :=
  (TopCat.Sheaf.restrict AddCommGrpCat.{0} (Opens.isOpenEmbedding (X := ambientTop) W)).obj
    (ambientPoleAdditiveSheaf p k)

open OAI.NumberTheory.PadicHodge.IntegralComparison.ZariskiHomeomorphism in
set_option maxHeartbeats 1750000 in
private def chartTransportPoleIso (a : AmbientChartIndex) (W : Opens CompactAmbient)
    (hW : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source) (p k : ℕ) :
    (sheafEquiv (chartDomHomeomorph a W hW).symm AddCommGrpCat.{0}).functor.obj (restrictedAmbientPole p k W) ≅
      (TopCat.Sheaf.restrict AddCommGrpCat.{0} (Opens.isOpenEmbedding (X := TopCat.of AmbientModel) (chartPreimageOpen a W))).obj
        (affinePoleAdditiveSheaf a p k) := by
  let U := chartPreimageOpen a W
  let e := chartDomHomeomorph a W hW
  let A : Opens U ⥤ Opens CompactAmbient := (opensEquiv e.symm).inverse ⋙
    (Opens.isOpenEmbedding (X := ambientTop) W).functor
  let B : Opens U ⥤ Opens CompactAmbient := (Opens.isOpenEmbedding (X := TopCat.of AmbientModel) U).functor ⋙
    (affineChartMap_isOpenEmbedding a).functor
  have eh (x : U) : (e x).val = ambientChartParametrization a x.val := rfl
  have hobj (V : Opens U) : A.obj V = B.obj V := by
    ext z
    change (∃ x : W, e.symm x ∈ V ∧ x.val = z) ↔
      ∃ y, (∃ x : U, x ∈ V ∧ x.val = y) ∧ ambientChartParametrization a y = z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(e.symm x).val, ⟨e.symm x, hx, rfl⟩, (eh _).symm.trans (congrArg Subtype.val (e.apply_symm_apply x))⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, (e.symm_apply_apply x).symm ▸ hx, eh x⟩
  let O : A ≅ B := NatIso.ofComponents (fun V => eqToIso (hobj V)) (fun _ => Subsingleton.elim _ _)
  exact ObjectProperty.isoMk _ (Functor.isoWhiskerRight (NatIso.op O).symm (ambientPoleAdditiveSheaf p k).obj)

open OAI.NumberTheory.PadicHodge.IntegralComparison.ZariskiHomeomorphism in
set_option maxHeartbeats 1700000 in
/-- Native analytic pole-sheaf cohomology vanishes on the genuine finite
ambient coordinate intersections used in Čech descent. -/
theorem ambientPoleIntersection_acyclic (b punctured : Bool) (i : Fin 5) (s : Finset (Fin 5)) (hi : i ∈ s)
    (p k n : ℕ) :
    Subsingleton (Sheaf.H.{0} (restrictedAmbientPole p k (relativeAmbientIntersection b punctured s)) (n + 1)) := by
  let W := relativeAmbientIntersection b punctured s
  let U := chartPreimageOpen (b, i) W
  let hW := relativeAmbientIntersection_subset_chart b punctured i s hi
  let e := chartDomHomeomorph (b, i) W hW
  let H := Sheaf.functorH.{0} (Opens.grothendieckTopology U) (n + 1)
  let j := H.mapIso (chartTransportPoleIso (b, i) W hW p k)
  let h := cohomologyEquiv e.symm AddCommGrpCat.{0} (AddCommGrpCat.of (ULift.{0} ℤ))
    (restrictedAmbientPole p k W) (n + 1)
  let R := TopCat.Sheaf.restrict AddCommGrpCat.{0} (Opens.isOpenEmbedding (X := TopCat.of AmbientModel) U)
  let : Subsingleton (H.obj (R.obj (affinePoleAdditiveSheaf (b, i) p k))) :=
    affinePoleIntersection_acyclic b punctured i s hi p k n
  exact ((ConcreteCategory.bijective_of_isIso j.hom).injective.comp h.injective).subsingleton

#print axioms affinePoleFrameProjection
#print axioms affinePoleFrameInclusion
#print axioms affinePoleFrame_total
#print axioms affinePoleIntersection_acyclic
#print axioms ambientPoleIntersection_acyclic

end

end MumfordUpstream.CubicAmbientTopology
