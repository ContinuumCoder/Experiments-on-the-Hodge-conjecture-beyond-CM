import MumfordUpstream.GaussianWeierstrassCompactDegree
import MumfordUpstream.BirationalPushPull

/-! A proper smooth representative of the Gaussian degree and the
resulting rational cohomological normalization. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.GaussianWeierstrassProjective
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Cycles.Functoriality
open scoped MonoidalCategory AlgebraicGeometry

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (X : CS) := Foundations.Scheme.SmoothProjective.ProjectivePresentation X.left X.hom
private abbrev Vty := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

private theorem graphPair_isImmersion {U X Y : CS} (i : U ⟶ X) (v : U ⟶ Y)
    [IsOpenImmersion i.left] [IsSeparated Y.hom] :
    IsImmersion (pullback.lift i.left v.left (i.w.trans v.w.symm) :
      U.left ⟶ pullback X.hom Y.hom) := by
  let e := pullback.congrHom v.w (rfl : Y.hom = Y.hom)
  let f := pullback.lift (𝟙 U.left) v.left (Category.id_comp (v.left ≫ Y.hom))
  let g := pullback.map U.hom Y.hom X.hom Y.hom i.left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans i.w.symm) (by simp)
  have h : (pullback.lift i.left v.left (i.w.trans v.w.symm) :
      U.left ⟶ pullback X.hom Y.hom) = f ≫ e.hom ≫ g := by
    apply pullback.hom_ext <;> simp [f, g, e, pullback.map]
  let : IsClosedImmersion f := inferInstanceAs
    (IsClosedImmersion (pullback.lift (𝟙 U.left) v.left (Category.id_comp (v.left ≫ Y.hom))))
  let : IsOpenImmersion g := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (f := U.hom) (g := Y.hom) (f' := X.hom) (g' := Y.hom)
    (inferInstance : IsOpenImmersion i.left) (inferInstance : IsOpenImmersion (𝟙 Y.left))
    i.w.symm (Category.id_comp Y.hom).symm
  rw [h]
  infer_instance

theorem resolveImagePreservingSource {U T : CS} (g : U ⟶ T)
    [IsIntegral U.left] [Smooth U.hom] [QuasiCompact g.left] [IsImmersion g.left]
    (P : Presentation T) :
    ∃ (R : Vty) (r : R.toOver ⟶ T) (j : U ⟶ R.toOver),
      IsProper r.left ∧ IsOpenImmersion j.left ∧ j ≫ r = g ∧
        IsPullback (𝟙 U.left) j.left g.left r.left := by
  let Z := Over.mk (g.left.imageι ≫ T.hom)
  let i : Z ⟶ T := Over.homMk g.left.imageι rfl
  let u : U ⟶ Z := Over.homMk g.left.toImage (by
    change g.left.toImage ≫ g.left.imageι ≫ T.hom = U.hom
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, g.w])
  let : IsIntegral Z.left := Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral g.left
  let : IsOpenImmersion u.left := inferInstanceAs (IsOpenImmersion g.left.toImage)
  let PZ : Presentation Z := ⟨P.ambientDimension, i.left ≫ P.embedding, by
    let : IsClosedImmersion P.embedding := P.closedImmersion
    change IsClosedImmersion (g.left.imageι ≫ P.embedding)
    infer_instance, by rw [Category.assoc, P.over_base, i.w]⟩
  let f := Z.hom
  let : LocallyOfFinitePresentation f := PZ.locallyOfFinitePresentation
  obtain ⟨R, π, hπ, hProper, _, hIso⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Z.left f PZ
  let Q := π ∣_ f.smoothLocus
  let : IsIso Q := hIso
  let i₀ := f.smoothLocus.ι
  let k := (π ⁻¹ᵁ f.smoothLocus).ι
  let : Smooth (u.left ≫ f) := u.w.symm ▸ inferInstance
  have hRange : range u.left ⊆ range i₀ := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ u.left ⁻¹ᵁ f.smoothLocus := by
      rw [u.left.preimage_smoothLocus_eq f, Scheme.Hom.smoothLocus_eq_top (u.left ≫ f)]
      trivial
    exact ⟨⟨u.left x, hx⟩, rfl⟩
  let v := IsOpenImmersion.lift i₀ u.left hRange
  have hv : v ≫ i₀ = u.left := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (v ≫ i₀) := hv.symm ▸ inferInstance
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v i₀
  let j := v ≫ inv Q ≫ k
  have hQ : Q ≫ i₀ = k ≫ π := morphismRestrict_ι π f.smoothLocus
  have hj : j ≫ π = u.left := by
    change (v ≫ inv Q ≫ k) ≫ π = _
    rw [Category.assoc, Category.assoc, ← hQ, IsIso.inv_hom_id_assoc, hv]
  let π' : R.toOver ⟶ Z := Over.homMk π hπ
  let j' : U ⟶ R.toOver := Over.homMk j (by
    change j ≫ R.structureMap = _
    rw [← hπ, ← Category.assoc, hj]
    exact u.w)
  let : IsProper π'.left := hProper
  refine ⟨R, π' ≫ i, j', ?_, ?_, ?_, ?_⟩
  · change IsProper (π ≫ g.left.imageι)
    infer_instance
  · change IsOpenImmersion j
    dsimp only [j]
    infer_instance
  · apply Over.OverMorphism.ext
    change j ≫ π ≫ g.left.imageι = _
    rw [← Category.assoc, hj]
    exact g.left.toImage_imageι
  · have h₁ : IsPullback (𝟙 U.left) (v ≫ inv Q) v Q :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    have h₂ : IsPullback Q k i₀ π := isPullback_morphismRestrict π f.smoothLocus
    have h₃ : IsPullback (𝟙 U.left) j u.left π := by
      simpa only [j, Category.assoc, hv] using h₁.paste_vert h₂
    have h₄ : IsPullback (𝟙 U.left) u.left g.left i.left :=
      IsPullback.of_horiz_isIso_mono ⟨by
        rw [Category.id_comp]
        exact (Scheme.Hom.toImage_imageι g.left).symm⟩
    change IsPullback (𝟙 U.left) j g.left (π ≫ i.left)
    simpa only [Category.id_comp] using h₃.paste_horiz h₄

private theorem resolveTargetLift {Y : CS}
    (P : Presentation Y) [IsIntegral Y.left] [IsSeparated Y.hom]
    (R : Vty) (q : R.toOver ⟶ Y)
    (hq : IsProper q.left)
    (hη : q.left (genericPoint R.carrier) = genericPoint Y.left)
    (hDegree : q.left.residueDegree (genericPoint R.carrier) = 1536) :
    ∃ (D W : Vty) (f : D.toOver ⟶ W.toOver) (π : W.toOver ⟶ Y)
        (r : D.toOver ⟶ R.toOver),
      IsProper f.left ∧ IsProper π.left ∧ IsProper r.left ∧
      r ≫ q = f ≫ π ∧ f.left (genericPoint D.carrier) = genericPoint W.carrier ∧
      f.left.residueDegree (genericPoint D.carrier) = 1536 := by
  let : LocallyOfFinitePresentation Y.hom := P.locallyOfFinitePresentation
  obtain ⟨W, τ, hτ, hτp, ⟨e, he⟩, _⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Y.left Y.hom P
  let π : W.toOver ⟶ Y := Over.homMk τ hτ
  let : IsIntegral R.toOver.left := inferInstanceAs (IsIntegral R.carrier)
  let : IsIntegral W.toOver.left := inferInstanceAs (IsIntegral W.carrier)
  let : IsProper π.left := hτp
  let : IsProper q.left := hq
  let O := q.left ⁻¹ᵁ e.target
  have h₀ : genericPoint Y.left ∈ e.target := by
    apply ((genericPoint_spec Y.left).mem_open_set_iff e.target.isOpen).mpr
    simpa only [Set.univ_inter] using e.dense_target.nonempty
  let : Nonempty e.target := ⟨⟨genericPoint Y.left, h₀⟩⟩
  have h₁ : genericPoint R.carrier ∈ O := by
    change q.left (genericPoint R.carrier) ∈ e.target
    exact hη.symm ▸ h₀
  let : Nonempty O := ⟨⟨genericPoint R.carrier, h₁⟩⟩
  let U := AnalyticRestriction.Construction.openSchemeOver R.toOver O
  let j := AnalyticRestriction.Construction.openSchemeInclusion R.toOver O
  let s := q.left ∣_ e.target
  let v₀ : U.left ⟶ W.toOver.left := s ≫ e.iso.inv ≫ e.source.ι
  have hv : v₀ ≫ π.left = j.left ≫ q.left := by
    change (s ≫ e.iso.inv ≫ e.source.ι) ≫ τ = O.ι ≫ q.left
    rw [Category.assoc, Category.assoc, he, e.iso.inv_hom_id_assoc]
    exact morphismRestrict_ι q.left e.target
  let v : U ⟶ W.toOver := Over.homMk v₀ (by
    change v₀ ≫ W.toOver.hom = _
    rw [← π.w, ← Category.assoc, hv, Category.assoc, q.w]
    exact j.w)
  let M := pullback q.left π.left
  let B := Over.mk (pullback.fst q.left π.left ≫ R.toOver.hom)
  let p₁ : B ⟶ R.toOver := Over.homMk (pullback.fst q.left π.left) rfl
  let p₂ : B ⟶ W.toOver := Over.homMk (pullback.snd q.left π.left) (by
    change pullback.snd q.left π.left ≫ W.toOver.hom =
      pullback.fst q.left π.left ≫ R.toOver.hom
    rw [← π.w, ← q.w, ← Category.assoc, ← Category.assoc, pullback.condition])
  let g₀ : U.left ⟶ M := pullback.lift (f := q.left) (g := π.left) j.left v.left hv.symm
  have hgf : g₀ ≫ pullback.fst q.left π.left = j.left := pullback.lift_fst _ _ _
  have hgs : g₀ ≫ pullback.snd q.left π.left = v.left := pullback.lift_snd _ _ _
  let g : U ⟶ B := Over.homMk g₀ (by
    change g₀ ≫ pullback.fst q.left π.left ≫ R.toOver.hom = _
    rw [← Category.assoc, hgf]
    exact j.w)
  let eq := pullback.congrHom q.w π.w
  let m : M ⟶ (R.toOver ⊗ W.toOver).left := pullback.mapDesc q.left π.left Y.hom ≫ eq.hom
  have hmf : m ≫ pullback.fst R.toOver.hom W.toOver.hom = pullback.fst q.left π.left := by
    simp [m, eq, pullback.mapDesc]
  have hms : m ≫ pullback.snd R.toOver.hom W.toOver.hom = pullback.snd q.left π.left := by
    simp [m, eq, pullback.mapDesc]
  let : IsClosedImmersion m := by dsimp only [m]; infer_instance
  let T := Albanese.Construction.SegreClosed.tensorProjectivePresentation R.toOver W.toOver
    R.presentation.projective W.presentation.projective
  let P' : Presentation B := ⟨T.ambientDimension, m ≫ T.embedding, by
    let : IsClosedImmersion T.embedding := T.closedImmersion
    infer_instance, by
    rw [Category.assoc, T.over_base]
    change m ≫ pullback.fst R.toOver.hom W.toOver.hom ≫ R.structureMap = _
    rw [← Category.assoc, hmf]
    rfl⟩
  let : IsSeparated W.toOver.hom := by
    let : IsProper W.toOver.hom := W.presentation.projective.isProper
    infer_instance
  have hm : g₀ ≫ m = pullback.lift j.left v.left (j.w.trans v.w.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hmf]
      rw [hgf, pullback.lift_fst]
    · rw [Category.assoc, hms]
      rw [hgs, pullback.lift_snd]
  let : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion O.ι)
  let : IsImmersion (g₀ ≫ m) := hm.symm ▸ graphPair_isImmersion j v
  let : IsImmersion g.left := IsImmersion.of_comp g₀ m
  let : IsNoetherian R.carrier := R.presentation.projective.isNoetherian
  let : NoetherianSpace R.toOver.left := inferInstanceAs (NoetherianSpace R.carrier)
  let : NoetherianSpace U.left := by
    change NoetherianSpace (↥(O : Set R.toOver.left))
    infer_instance
  let : QuasiCompact g.left := inferInstance
  let : IsIntegral U.left := inferInstanceAs (IsIntegral O.toScheme)
  let : Smooth U.hom := by
    change Smooth (O.ι ≫ R.structureMap)
    let : Smooth R.structureMap := R.presentation.smooth
    infer_instance
  obtain ⟨D, b, k, hb, hk, hk₀, _⟩ := resolveImagePreservingSource g P'
  let : IsIntegral D.toOver.left := inferInstanceAs (IsIntegral D.carrier)
  let : IsOpenImmersion k.left := hk
  let : IsProper b.left := hb
  let : IsProper p₁.left := inferInstanceAs (IsProper (pullback.fst q.left π.left))
  let : IsProper p₂.left := inferInstanceAs (IsProper (pullback.snd q.left π.left))
  let f := b ≫ p₂
  let r := b ≫ p₁
  have hProper : IsProper f.left := by change IsProper (b.left ≫ p₂.left); infer_instance
  have hRProper : IsProper r.left := by change IsProper (b.left ≫ p₁.left); infer_instance
  have hEq : r ≫ q = f ≫ π := by
    apply Over.OverMorphism.ext
    change (b.left ≫ pullback.fst q.left π.left) ≫ q.left =
      (b.left ≫ pullback.snd q.left π.left) ≫ π.left
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hcharts : k.left ≫ f.left = v₀ := by
    change k.left ≫ (b.left ≫ pullback.snd q.left π.left) = _
    rw [← Category.assoc]
    have h := congrArg Over.Hom.left hk₀
    change k.left ≫ b.left = g₀ at h
    rw [h, hgs]
    rfl
  let : IsIntegral e.target.toScheme := inferInstance
  have hgen : s (genericPoint U.left) = genericPoint e.target.toScheme :=
    RestrictionDegree.Construction.restrictedSchemeMap_genericPoint q hη e.target
  have hGen : f.left (genericPoint D.carrier) = genericPoint W.carrier := by
    have h := congrArg (fun t : U.left ⟶ W.carrier => t (genericPoint U.left)) hcharts
    change f.left (k.left (genericPoint U.left)) =
      (e.iso.inv ≫ e.source.ι) (s (genericPoint U.left)) at h
    rw [genericPoint_eq_of_isOpenImmersion k.left, hgen] at h
    let : IsOpenImmersion (e.iso.inv ≫ e.source.ι) := inferInstance
    rw [genericPoint_eq_of_isOpenImmersion (e.iso.inv ≫ e.source.ι)] at h
    exact h
  have hDeg : f.left.residueDegree (genericPoint D.carrier) = 1536 := by
    have h := congrArg (fun t : U.left ⟶ W.carrier => t.residueDegree (genericPoint U.left)) hcharts
    rw [ResidueDegree.Construction.residueDegree_pre_immersion,
      genericPoint_eq_of_isOpenImmersion k.left] at h
    change _ = (s ≫ (e.iso.inv ≫ e.source.ι)).residueDegree _ at h
    let : IsOpenImmersion (e.iso.inv ≫ e.source.ι) := inferInstance
    rw [ResidueDegree.Construction.residueDegree_post_immersion] at h
    exact h.trans ((RestrictionDegree.Construction.restrictedSchemeMap_residueDegree q e.target).trans hDegree)
  exact ⟨D, W, f, π, r, hProper, hτp, hRProper, hEq, hGen, hDeg⟩

theorem equal_complexDimension_of_degree {D W : Vty} (f : D.toOver ⟶ W.toOver)
    (hη : f.left (genericPoint D.carrier) = genericPoint W.carrier)
    (hDegree : 0 < f.left.residueDegree (genericPoint D.carrier)) :
    D.complexDimension = W.complexDimension := by
  let : IsIntegral D.toOver.left := inferInstanceAs (IsIntegral D.carrier)
  let : IsIntegral W.toOver.left := inferInstanceAs (IsIntegral W.carrier)
  let s := W.toOver.hom
  let := Foundations.Scheme.FunctionFieldScalar.functionFieldScalarAlgebra s
  let := Foundations.Scheme.FunctionFieldScalar.functionFieldScalarAlgebra (f.left ≫ s)
  let := (FunctionFields.Construction.genericFieldMap f.left hη).hom.toAlgebra
  let : IsScalarTower ℂ W.toOver.left.functionField D.toOver.left.functionField :=
    IsScalarTower.of_algHom (FunctionFields.Construction.genericFieldAlgHom f.left hη s)
  have hRank := ResidueDegree.Construction.genericFieldMap_finrank_eq_residueDegree f.left hη
  let : Module.Finite W.toOver.left.functionField D.toOver.left.functionField :=
    Module.finite_of_finrank_pos (hRank.symm ▸ hDegree)
  let : Algebra.IsAlgebraic W.toOver.left.functionField D.toOver.left.functionField := inferInstance
  have h := trdeg_add_eq ℂ W.toOver.left.functionField (A := D.toOver.left.functionField)
  have h₀ : Algebra.trdeg W.toOver.left.functionField D.toOver.left.functionField = 0 := trdeg_eq_zero
  rw [h₀, add_zero] at h
  rw [D.complexDimension_eq_transcendenceDimension, W.complexDimension_eq_transcendenceDimension]
  change Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension D.toOver.hom =
    Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension s
  rw [← f.w]
  exact congrArg Cardinal.toNat h.symm

/-- A proper morphism of genuine smooth projective models realizes the
Gaussian comparison and has the exact rational push-pull factor (1536). -/
theorem exists_gaussianWeierstrass_resolvedPushPull
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃ (D W : Vty) (f : D.toOver ⟶ W.toOver) (π : W.toOver ⟶ gaussianWeierstrassProjective p),
      IsProper f.left ∧ IsProper π.left ∧
      f.left.residueDegree (genericPoint D.carrier) = 1536 ∧
      D.complexDimension = W.complexDimension ∧
      ∀ (m n : ℕ) (hD : m + n = 2 * D.complexDimension) (hW : m + n = 2 * W.complexDimension)
        (a : W.rationalCohomology m), pushforward f m m n hD hW (pullback f m a) = (1536 : ℚ) • a := by
  obtain ⟨R, q, j, hqp, hj, hchart, hη, hDegree⟩ := exists_gaussianWeierstrassSmoothComparison_of_degree p hp
  let Y := gaussianWeierstrassProjective p
  let : IsProper Y.hom := gaussianWeierstrassProjective_isProper p
  obtain ⟨P⟩ := gaussianWeierstrassProjective_projective p
  obtain ⟨D, W, f, π, r, hf, hπ, hr, hEq, hGen, hDeg⟩ :=
    resolveTargetLift P R q hqp hη hDegree
  refine ⟨D, W, f, π, hf, hπ, hDeg, equal_complexDimension_of_degree f hGen (by rw [hDeg]; decide), ?_⟩
  intro m n hD hW a
  rw [pushforward_pullback_of_genericPoint f hf hGen m n hD hW, hDeg]
  rfl

#print axioms exists_gaussianWeierstrass_resolvedPushPull

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
