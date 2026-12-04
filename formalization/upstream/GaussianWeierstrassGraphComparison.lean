import MumfordUpstream.GaussianWeierstrassProjective
import MumfordUpstream.GaussianSmoothGraph
import MumfordUpstream.GaussianWeierstrassFinite

/-! The closure of the graph comparing the compact ordered Gaussian
model with the projective Weierstrass model over the original parameter. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.GaussianWeierstrassProjective
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped MonoidalCategory AlgebraicGeometry

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 5000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (X : CS) := Foundations.Scheme.SmoothProjective.ProjectivePresentation X.left X.hom
private abbrev L := compactPeriodParameterLine

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev U := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev V := affineSchemeOver ℂ (WeierstrassOpenRing p)
private abbrev X := gaussianCompactGraph p hp
private abbrev Y := gaussianWeierstrassProjective p
private abbrev a := gaussianCompactGraphParameter p hp
private abbrev b := gaussianWeierstrassProjectiveParameter p
private abbrev c := gaussianOrderedAffineParameter p

private def markedToWeierstrass : U p ⟶ Y p :=
  gaussianWeierstrassOpenMap p ≫ gaussianWeierstrassProjectiveOpen p

private theorem markedToWeierstrass_parameter : markedToWeierstrass p ≫ b p = c p := by
  rw [markedToWeierstrass, Category.assoc, gaussianWeierstrassProjectiveOpen_parameter,
    gaussianWeierstrassOpenMap_parameter]

private theorem targetParameter_proper : IsProper (b p).left := by
  let h := (b p).left
  let : IsSeparated L.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  have : IsProper (h ≫ L.hom) := (b p).w.symm ▸ gaussianWeierstrassProjective_isProper p
  exact IsProper.of_comp h L.hom

private abbrev M := pullback (a p hp).left (b p).left
private abbrev N := pullback (c p).left (b p).left

private def affineGraph : (U p).left ⟶ N p :=
  pullback.lift (𝟙 _) (markedToWeierstrass p).left
    (by rw [Category.id_comp, ← Over.comp_left, markedToWeierstrass_parameter])

private theorem affineGraph_isClosedImmersion : IsClosedImmersion (affineGraph p) := by
  let t := markedToWeierstrass p
  let : IsProper (b p).left := targetParameter_proper p
  let e := pullback.congrHom
    (congrArg Over.Hom.left (markedToWeierstrass_parameter p)) (rfl : (b p).left = (b p).left)
  let g := pullback.lift (𝟙 (U p).left) t.left (Category.id_comp (t.left ≫ (b p).left))
  have h : affineGraph p = g ≫ e.hom := by
    apply pullback.hom_ext <;> simp [affineGraph, g, e, t]
  rw [h]
  let : IsClosedImmersion g := inferInstanceAs
    (IsClosedImmersion (pullback.lift (𝟙 _) t.left (Category.id_comp (t.left ≫ (b p).left))))
  infer_instance

private def openAmbientMap : N p ⟶ M p hp :=
  pullback.map (c p).left (b p).left (a p hp).left (b p).left
    (gaussianAffineGraphOpen p hp).left (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Over.comp_left, gaussianAffineGraphOpen_parameter]) (by simp)

private theorem openAmbientMap_isOpenImmersion : IsOpenImmersion (openAmbientMap p hp) := by
  unfold openAmbientMap
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (gaussianAffineGraphOpen_isOpenImmersion p hp) (inferInstance : IsOpenImmersion (𝟙 (Y p).left))
    (congrArg Over.Hom.left (gaussianAffineGraphOpen_parameter p hp)).symm
    (Category.id_comp (b p).left).symm

private def graphInProduct : (U p).left ⟶ M p hp :=
  affineGraph p ≫ openAmbientMap p hp

private instance graphInProduct_isImmersion : IsImmersion (graphInProduct p hp) := by
  let : IsClosedImmersion (affineGraph p) := affineGraph_isClosedImmersion p
  let : IsOpenImmersion (openAmbientMap p hp) := openAmbientMap_isOpenImmersion p hp
  unfold graphInProduct
  infer_instance

private theorem ambient_isProper : IsProper (pullback.fst (a p hp).left (b p).left ≫ (X p hp).hom) := by
  let : IsProper (b p).left := targetParameter_proper p
  let : IsProper (X p hp).hom := gaussianCompactGraph_isProper p hp
  infer_instance

private instance graphInProduct_quasiCompact : QuasiCompact (graphInProduct p hp) := by
  have h := ambient_isProper p hp
  have : (M p hp).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (pullback.fst (a p hp).left (b p).left ≫ (X p hp).hom)]
    infer_instance
  let : CompactSpace (U p).left := inferInstanceAs (CompactSpace (Spec (.of (OrderedAffineRing p))))
  infer_instance

@[reassoc] private theorem graphInProduct_fst :
    graphInProduct p hp ≫ pullback.fst (a p hp).left (b p).left =
      (gaussianAffineGraphOpen p hp).left := by
  simp [graphInProduct, affineGraph, openAmbientMap, pullback.map]

private theorem graphInProduct_snd :
    graphInProduct p hp ≫ pullback.snd (a p hp).left (b p).left =
      (markedToWeierstrass p).left := by
  simp [graphInProduct, affineGraph, openAmbientMap, pullback.map]

/-- The closed scheme image of the comparison graph over the same
parameter line. -/
def gaussianWeierstrassComparison : CS :=
  Over.mk ((graphInProduct p hp).imageι ≫ pullback.fst (a p hp).left (b p).left ≫ (X p hp).hom)

def gaussianComparisonToOrdered : gaussianWeierstrassComparison p hp ⟶ X p hp :=
  Over.homMk ((graphInProduct p hp).imageι ≫ pullback.fst (a p hp).left (b p).left) (Category.assoc _ _ _)

def gaussianComparisonToWeierstrass : gaussianWeierstrassComparison p hp ⟶ Y p :=
  Over.homMk ((graphInProduct p hp).imageι ≫ pullback.snd (a p hp).left (b p).left) (by
    change ((graphInProduct p hp).imageι ≫ pullback.snd (a p hp).left (b p).left) ≫ (Y p).hom =
      (graphInProduct p hp).imageι ≫ pullback.fst (a p hp).left (b p).left ≫ (X p hp).hom
    rw [Category.assoc, ← (b p).w, ← (a p hp).w, pullback.condition_assoc])

theorem gaussianComparison_parameter :
    gaussianComparisonToOrdered p hp ≫ a p hp = gaussianComparisonToWeierstrass p hp ≫ b p := by
  apply Over.OverMorphism.ext
  change ((graphInProduct p hp).imageι ≫ pullback.fst (a p hp).left (b p).left) ≫ (a p hp).left =
    ((graphInProduct p hp).imageι ≫ pullback.snd (a p hp).left (b p).left) ≫ (b p).left
  rw [Category.assoc, Category.assoc, pullback.condition]

def gaussianAffineComparisonOpen : U p ⟶ gaussianWeierstrassComparison p hp :=
  Over.homMk (graphInProduct p hp).toImage (by
    change (graphInProduct p hp).toImage ≫ (graphInProduct p hp).imageι ≫
      pullback.fst (a p hp).left (b p).left ≫ (X p hp).hom = _
    rw [← Category.assoc, ← Category.assoc, Scheme.Hom.toImage_imageι,
      graphInProduct_fst, (gaussianAffineGraphOpen p hp).w])

theorem gaussianAffineComparisonOpen_isOpenImmersion :
    IsOpenImmersion (gaussianAffineComparisonOpen p hp).left := by
  change IsOpenImmersion (graphInProduct p hp).toImage
  infer_instance

theorem gaussianAffineComparisonOpen_toOrdered :
    gaussianAffineComparisonOpen p hp ≫ gaussianComparisonToOrdered p hp = gaussianAffineGraphOpen p hp := by
  apply Over.OverMorphism.ext
  change (graphInProduct p hp).toImage ≫ (graphInProduct p hp).imageι ≫ pullback.fst (a p hp).left (b p).left = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, graphInProduct_fst]

theorem gaussianAffineComparisonOpen_toWeierstrass :
    gaussianAffineComparisonOpen p hp ≫ gaussianComparisonToWeierstrass p hp =
      gaussianWeierstrassOpenMap p ≫ gaussianWeierstrassProjectiveOpen p := by
  apply Over.OverMorphism.ext
  change (graphInProduct p hp).toImage ≫ (graphInProduct p hp).imageι ≫ pullback.snd (a p hp).left (b p).left = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, graphInProduct_snd]
  rfl

private theorem openAmbientMap_range :
    range (openAmbientMap p hp) =
      pullback.fst (a p hp).left (b p).left ⁻¹' range (gaussianAffineGraphOpen p hp).left := by
  unfold openAmbientMap
  rw [Scheme.Pullback.range_map]
  simp

theorem schemeImage_range_in_open {D E S : Scheme} (f : D ⟶ S) [QuasiCompact f]
    (g : D ⟶ E) [IsClosedImmersion g] (m : E ⟶ S) [IsOpenImmersion m] (h : f = g ≫ m) :
    range f.toImage = f.imageι ⁻¹' range m := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨g z, ?_⟩
    have he := congrArg (fun k : D ⟶ S => k z) (f.toImage_imageι.trans h)
    exact he.symm
  · intro hx
    obtain ⟨y, hy⟩ := hx
    have hix : f.imageι x ∈ closure (range f) := by
      rw [← Scheme.Hom.support_ker f, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    have hS : range f = m '' range g := by rw [h, ← Set.range_comp]; rfl
    have hy' : y ∈ closure (range g) := by
      rw [m.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image, Set.mem_preimage, ← hS, hy]
      exact hix
    have hg : IsClosed (range g) := (IsClosedImmersion.isClosedEmbedding g).isClosed_range
    obtain ⟨z, hz⟩ := hg.closure_eq ▸ hy'
    refine ⟨z, f.imageι.isEmbedding.injective ?_⟩
    have hz' := congrArg (fun k : D ⟶ S => k z) (f.toImage_imageι.trans h)
    exact hz'.trans ((congrArg (fun w => m w) hz).trans hy)

/-- The closure has precisely the original graph over the marked open. -/
theorem gaussianAffineComparisonOpen_range :
    range (gaussianAffineComparisonOpen p hp).left =
      (gaussianComparisonToOrdered p hp).left ⁻¹' range (gaussianAffineGraphOpen p hp).left := by
  let : IsClosedImmersion (affineGraph p) := affineGraph_isClosedImmersion p
  let : IsOpenImmersion (openAmbientMap p hp) := openAmbientMap_isOpenImmersion p hp
  have h := schemeImage_range_in_open (graphInProduct p hp) (affineGraph p) (openAmbientMap p hp) rfl
  rw [openAmbientMap_range] at h
  exact h

theorem gaussianAffineComparisonOpen_isPullback :
    IsPullback (𝟙 (U p).left) (gaussianAffineComparisonOpen p hp).left
      (gaussianAffineGraphOpen p hp).left (gaussianComparisonToOrdered p hp).left := by
  let : IsOpenImmersion (gaussianAffineComparisonOpen p hp).left :=
    gaussianAffineComparisonOpen_isOpenImmersion p hp
  let : IsOpenImmersion (gaussianAffineGraphOpen p hp).left :=
    gaussianAffineGraphOpen_isOpenImmersion p hp
  apply IsOpenImmersion.isPullback
  · rw [Category.id_comp, ← Over.comp_left, gaussianAffineComparisonOpen_toOrdered]
  · apply TopologicalSpace.Opens.ext
    exact (gaussianAffineComparisonOpen_range p hp).symm

private abbrev M₀ := pullback (a p hp).left (gaussianWeierstrassParameter p).left

private def targetChartMap : M₀ p hp ⟶ M p hp :=
  pullback.map (a p hp).left (gaussianWeierstrassParameter p).left (a p hp).left (b p).left
    (𝟙 _) (gaussianWeierstrassProjectiveOpen p).left (𝟙 _) (by simp)
    (by rw [Category.comp_id, ← Over.comp_left, gaussianWeierstrassProjectiveOpen_parameter])

private theorem targetChartMap_isOpenImmersion : IsOpenImmersion (targetChartMap p hp) := by
  unfold targetChartMap
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion (𝟙 (X p hp).left))
    (gaussianWeierstrassProjectiveOpen_isOpenImmersion p) (Category.id_comp (a p hp).left).symm
    (congrArg Over.Hom.left (gaussianWeierstrassProjectiveOpen_parameter p)).symm

private def targetChartGraph : (U p).left ⟶ M₀ p hp :=
  pullback.lift (gaussianAffineGraphOpen p hp).left (gaussianWeierstrassOpenMap p).left (by
    rw [← Over.comp_left, ← Over.comp_left, gaussianAffineGraphOpen_parameter,
      gaussianWeierstrassOpenMap_parameter])

private theorem targetChartGraph_comp_targetChartMap :
    targetChartGraph p hp ≫ targetChartMap p hp = graphInProduct p hp := by
  apply pullback.hom_ext
  · rw [graphInProduct_fst]
    simp [targetChartGraph, targetChartMap, pullback.map]
  · rw [graphInProduct_snd]
    simp [targetChartGraph, targetChartMap, markedToWeierstrass, pullback.map]

private theorem targetChartGraph_isClosedImmersion : IsClosedImmersion (targetChartGraph p hp) := by
  let f := targetChartGraph p hp
  let g := pullback.snd (a p hp).left (gaussianWeierstrassParameter p).left
  let : IsProper (a p hp).left := gaussianCompactGraphParameter_isProper p hp
  let : IsProper g := inferInstanceAs
    (IsProper (pullback.snd (a p hp).left (gaussianWeierstrassParameter p).left))
  have h : f ≫ g = (gaussianWeierstrassOpenMap p).left := by simp [f, g, targetChartGraph]
  let : IsFinite (gaussianWeierstrassOpenMap p).left := gaussianWeierstrassOpenMap_isFinite p
  let : IsProper (f ≫ g) := h.symm ▸ inferInstanceAs (IsProper (gaussianWeierstrassOpenMap p).left)
  let : IsProper f := IsProper.of_comp f g
  let : IsImmersion (f ≫ targetChartMap p hp) := targetChartGraph_comp_targetChartMap p hp ▸ inferInstance
  let : IsImmersion f := IsImmersion.of_comp f (targetChartMap p hp)
  apply IsClosedImmersion.of_isPreimmersion
  rw [← Set.image_univ]
  exact f.isClosedMap _ isClosed_univ

private theorem targetChartMap_range :
    range (targetChartMap p hp) =
      pullback.snd (a p hp).left (b p).left ⁻¹' range (gaussianWeierstrassProjectiveOpen p).left := by
  unfold targetChartMap
  rw [Scheme.Pullback.range_map]
  simp

/-- Finiteness on the affine chart ensures that the projective comparison
also has no added points over the marked Weierstrass open. -/
theorem gaussianAffineComparisonOpen_toWeierstrass_isPullback :
    IsPullback (gaussianWeierstrassOpenMap p).left (gaussianAffineComparisonOpen p hp).left
      (gaussianWeierstrassProjectiveOpen p).left (gaussianComparisonToWeierstrass p hp).left := by
  let : IsClosedImmersion (targetChartGraph p hp) := targetChartGraph_isClosedImmersion p hp
  let : IsOpenImmersion (targetChartMap p hp) := targetChartMap_isOpenImmersion p hp
  let : IsOpenImmersion (gaussianAffineComparisonOpen p hp).left :=
    gaussianAffineComparisonOpen_isOpenImmersion p hp
  let : IsOpenImmersion (gaussianWeierstrassProjectiveOpen p).left :=
    gaussianWeierstrassProjectiveOpen_isOpenImmersion p
  have h := schemeImage_range_in_open (graphInProduct p hp) (targetChartGraph p hp)
    (targetChartMap p hp) (targetChartGraph_comp_targetChartMap p hp).symm
  rw [targetChartMap_range] at h
  apply IsOpenImmersion.isPullback
  · rw [← Over.comp_left, ← Over.comp_left, gaussianAffineComparisonOpen_toWeierstrass]
  · apply TopologicalSpace.Opens.ext
    exact h.symm

theorem gaussianComparisonToOrdered_isProper : IsProper (gaussianComparisonToOrdered p hp).left := by
  let : IsProper (b p).left := targetParameter_proper p
  change IsProper ((graphInProduct p hp).imageι ≫ pullback.fst (a p hp).left (b p).left)
  infer_instance

theorem gaussianComparisonToWeierstrass_isProper : IsProper (gaussianComparisonToWeierstrass p hp).left := by
  let : IsProper (a p hp).left := gaussianCompactGraphParameter_isProper p hp
  change IsProper ((graphInProduct p hp).imageι ≫ pullback.snd (a p hp).left (b p).left)
  infer_instance

theorem gaussianWeierstrassComparison_isIntegral : IsIntegral (gaussianWeierstrassComparison p hp).left := by
  let : IsIntegral (U p).left := gaussianOrderedAffine_isIntegral p hp
  exact Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral (graphInProduct p hp)

theorem gaussianWeierstrassComparison_projective : Nonempty (Presentation (gaussianWeierstrassComparison p hp)) := by
  obtain ⟨P⟩ := gaussianCompactGraph_projective p hp
  obtain ⟨Q⟩ := gaussianWeierstrassProjective_projective p
  let T := Albanese.Construction.SegreClosed.tensorProjectivePresentation (X p hp) (Y p) P Q
  let : IsSeparated L.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  let e := pullback.congrHom (a p hp).w (b p).w
  let m : M p hp ⟶ (X p hp ⊗ Y p).left :=
    pullback.mapDesc (a p hp).left (b p).left L.hom ≫ e.hom
  let : IsClosedImmersion m := by dsimp only [m]; infer_instance
  let : IsClosedImmersion T.embedding := T.closedImmersion
  let i := (graphInProduct p hp).imageι
  refine ⟨⟨T.ambientDimension, i ≫ m ≫ T.embedding, ?_, ?_⟩⟩
  · change IsClosedImmersion ((graphInProduct p hp).imageι ≫ m ≫ T.embedding)
    infer_instance
  · rw [Category.assoc, Category.assoc, T.over_base]
    change i ≫ m ≫ pullback.fst (X p hp).hom (Y p).hom ≫ (X p hp).hom = _
    simp [m, e, i, pullback.mapDesc, gaussianWeierstrassComparison]

/-- A smooth projective resolution of the comparison graph that preserves
the entire marked affine graph. -/
theorem exists_gaussianWeierstrassComparisonResolution :
    ∃ (R : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety)
        (π : R.toOver ⟶ gaussianWeierstrassComparison p hp) (j : U p ⟶ R.toOver),
      IsProper π.left ∧ IsOpenImmersion j.left ∧ (j ≫ π = gaussianAffineComparisonOpen p hp) ∧
        IsPullback (𝟙 (U p).left) j.left (gaussianAffineComparisonOpen p hp).left π.left := by
  let Z := gaussianWeierstrassComparison p hp
  let f := Z.hom
  let u := gaussianAffineComparisonOpen p hp
  let : IsIntegral Z.left := gaussianWeierstrassComparison_isIntegral p hp
  let : IsOpenImmersion u.left := gaussianAffineComparisonOpen_isOpenImmersion p hp
  obtain ⟨P⟩ := gaussianWeierstrassComparison_projective p hp
  let : LocallyOfFinitePresentation f := P.locallyOfFinitePresentation
  obtain ⟨R, π, hπ, hProper, _, hIso⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Z.left f P
  let q := π ∣_ f.smoothLocus
  let : IsIso q := hIso
  let i := f.smoothLocus.ι
  let k := (π ⁻¹ᵁ f.smoothLocus).ι
  let : Smooth (u.left ≫ f) := u.w.symm ▸ gaussianOrderedAffine_smooth p
  have hRange : range u.left ⊆ range i := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ u.left ⁻¹ᵁ f.smoothLocus := by
      rw [u.left.preimage_smoothLocus_eq f, Scheme.Hom.smoothLocus_eq_top (u.left ≫ f)]
      trivial
    exact ⟨⟨u.left x, hx⟩, rfl⟩
  let v := IsOpenImmersion.lift i u.left hRange
  have hv : v ≫ i = u.left := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (v ≫ i) := hv.symm ▸ inferInstance
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v i
  let j := v ≫ inv q ≫ k
  have hq : q ≫ i = k ≫ π := morphismRestrict_ι π f.smoothLocus
  have hj : j ≫ π = u.left := by
    change (v ≫ inv q ≫ k) ≫ π = _
    rw [Category.assoc, Category.assoc, ← hq, IsIso.inv_hom_id_assoc, hv]
  let π' : R.toOver ⟶ Z := Over.homMk π hπ
  let j' : U p ⟶ R.toOver := Over.homMk j (by
    change j ≫ R.structureMap = _
    rw [← hπ, ← Category.assoc, hj]
    exact u.w)
  refine ⟨R, π', j', hProper, ?_, Over.OverMorphism.ext hj, ?_⟩
  · change IsOpenImmersion j
    dsimp only [j]
    infer_instance
  · have h₁ : IsPullback (𝟙 (U p).left) (v ≫ inv q) v q :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    have h₂ : IsPullback q k i π := isPullback_morphismRestrict π f.smoothLocus
    change IsPullback (𝟙 (U p).left) j u.left π
    simpa only [j, Category.assoc, hv] using h₁.paste_vert h₂

/-- The smooth projective comparison maps properly to the ordered compact
graph and to the Weierstrass compactification, over the original parameter. -/
theorem exists_gaussianWeierstrassSmoothComparison :
    ∃ (R : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety)
        (r : R.toOver ⟶ X p hp) (q : R.toOver ⟶ Y p) (j : U p ⟶ R.toOver),
      IsProper r.left ∧ IsProper q.left ∧ IsOpenImmersion j.left ∧
        r ≫ a p hp = q ≫ b p ∧
        j ≫ r = gaussianAffineGraphOpen p hp ∧
        j ≫ q = gaussianWeierstrassOpenMap p ≫ gaussianWeierstrassProjectiveOpen p ∧
        IsPullback (𝟙 (U p).left) j.left (gaussianAffineGraphOpen p hp).left r.left ∧
        IsPullback (gaussianWeierstrassOpenMap p).left j.left
          (gaussianWeierstrassProjectiveOpen p).left q.left := by
  obtain ⟨R, π, j, hπ, hj, h, hCartesian⟩ := exists_gaussianWeierstrassComparisonResolution p hp
  let r := gaussianComparisonToOrdered p hp
  let q := gaussianComparisonToWeierstrass p hp
  let : IsProper π.left := hπ
  let : IsProper r.left := gaussianComparisonToOrdered_isProper p hp
  let : IsProper q.left := gaussianComparisonToWeierstrass_isProper p hp
  refine ⟨R, π ≫ r, π ≫ q, j, ?_, ?_, hj, ?_, ?_, ?_, ?_, ?_⟩
  · change IsProper (π.left ≫ r.left)
    infer_instance
  · change IsProper (π.left ≫ q.left)
    infer_instance
  · rw [Category.assoc, Category.assoc, gaussianComparison_parameter]
  · rw [← Category.assoc, h, gaussianAffineComparisonOpen_toOrdered]
  · rw [← Category.assoc, h, gaussianAffineComparisonOpen_toWeierstrass]
  · simpa only [Category.id_comp, Over.comp_left] using
      (hCartesian.flip.paste_vert (gaussianAffineComparisonOpen_isPullback p hp).flip).flip
  · simpa only [Category.id_comp, Over.comp_left] using
      (hCartesian.flip.paste_vert (gaussianAffineComparisonOpen_toWeierstrass_isPullback p hp).flip).flip

#print axioms gaussianAffineComparisonOpen_isPullback
#print axioms gaussianAffineComparisonOpen_toWeierstrass_isPullback
#print axioms gaussianComparisonToOrdered_isProper
#print axioms gaussianComparisonToWeierstrass_isProper
#print axioms gaussianWeierstrassComparison_projective
#print axioms exists_gaussianWeierstrassSmoothComparison

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
