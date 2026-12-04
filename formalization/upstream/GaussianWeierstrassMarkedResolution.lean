import MumfordUpstream.GaussianWeierstrassResolvedTransfer
import MumfordUpstream.GaussianWeierstrassSmooth

/-! A compact graph comparison preserving the entire smooth marked
Weierstrass chart, with the original finite map on its inverse image. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Cubic
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassProjective
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Cycles.Functoriality
open scoped MonoidalCategory

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4800

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (X : CS) := Foundations.Scheme.SmoothProjective.ProjectivePresentation X.left X.hom
private abbrev Vty := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

private theorem resolveAlongSmoothChart {X Y : CS} (i : X ⟶ Y)
    [IsIntegral Y.left] [IsOpenImmersion i.left] [Smooth X.hom]
    (P : Presentation Y) :
    ∃ (W : Vty) (π : W.toOver ⟶ Y) (j : X ⟶ W.toOver),
      IsProper π.left ∧ IsOpenImmersion j.left ∧ j ≫ π = i ∧
        IsPullback (𝟙 X.left) j.left i.left π.left := by
  let f := Y.hom
  let : LocallyOfFinitePresentation f := P.locallyOfFinitePresentation
  obtain ⟨W, π, hπ, hProper, _, hIso⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Y.left f P
  let Q := π ∣_ f.smoothLocus
  let : IsIso Q := hIso
  let i₀ := f.smoothLocus.ι
  let k := (π ⁻¹ᵁ f.smoothLocus).ι
  let : Smooth (i.left ≫ f) := i.w.symm ▸ inferInstance
  have hRange : range i.left ⊆ range i₀ := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ i.left ⁻¹ᵁ f.smoothLocus := by
      rw [i.left.preimage_smoothLocus_eq f, Scheme.Hom.smoothLocus_eq_top (i.left ≫ f)]
      trivial
    exact ⟨⟨i.left x, hx⟩, rfl⟩
  let v := IsOpenImmersion.lift i₀ i.left hRange
  have hv : v ≫ i₀ = i.left := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (v ≫ i₀) := hv.symm ▸ inferInstance
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v i₀
  let j := v ≫ inv Q ≫ k
  have hQ : Q ≫ i₀ = k ≫ π := morphismRestrict_ι π f.smoothLocus
  have hj : j ≫ π = i.left := by
    change (v ≫ inv Q ≫ k) ≫ π = _
    rw [Category.assoc, Category.assoc, ← hQ, IsIso.inv_hom_id_assoc, hv]
  let π' : W.toOver ⟶ Y := Over.homMk π hπ
  let j' : X ⟶ W.toOver := Over.homMk j (by
    change j ≫ W.structureMap = _
    rw [← hπ, ← Category.assoc, hj]
    exact i.w)
  refine ⟨W, π', j', hProper, ?_, Over.OverMorphism.ext hj, ?_⟩
  · change IsOpenImmersion j
    dsimp only [j]
    infer_instance
  · have h₁ : IsPullback (𝟙 X.left) (v ≫ inv Q) v Q :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    have h₂ : IsPullback Q k i₀ π := isPullback_morphismRestrict π f.smoothLocus
    change IsPullback (𝟙 X.left) j i.left π
    simpa only [j, Category.assoc, hv] using h₁.paste_vert h₂

private theorem liftMarkedComparison {U V Y : CS} (R W : Vty)
    (q : R.toOver ⟶ Y) (π : W.toOver ⟶ Y) (a : U ⟶ V) (j : U ⟶ R.toOver)
    (i : V ⟶ W.toOver) (y : V ⟶ Y) (h : i ≫ π = y)
    (hCartesian : IsPullback a.left j.left y.left q.left)
    (hTarget : IsPullback (𝟙 V.left) i.left y.left π.left)
    [IsProper q.left] [IsProper π.left] [IsSeparated Y.hom]
    [IsIntegral U.left] [Smooth U.hom] [NoetherianSpace U.left] [IsOpenImmersion i.left] :
    ∃ (D : Vty) (f : D.toOver ⟶ W.toOver) (r : D.toOver ⟶ R.toOver) (k : U ⟶ D.toOver),
      IsProper f.left ∧ IsProper r.left ∧ IsOpenImmersion k.left ∧
      k ≫ r = j ∧ r ≫ q = f ≫ π ∧ k ≫ f = a ≫ i ∧
        IsPullback a.left k.left i.left f.left ∧
        IsPullback (𝟙 U.left) k.left j.left r.left := by
  let M := pullback q.left π.left
  let B := Over.mk (pullback.fst q.left π.left ≫ R.toOver.hom)
  let p₁ : B ⟶ R.toOver := Over.homMk (pullback.fst q.left π.left) rfl
  let p₂ : B ⟶ W.toOver := Over.homMk (pullback.snd q.left π.left) (by
    change pullback.snd q.left π.left ≫ W.toOver.hom =
      pullback.fst q.left π.left ≫ R.toOver.hom
    rw [← π.w, ← q.w, ← Category.assoc, ← Category.assoc, pullback.condition])
  have hComm : j.left ≫ q.left = (a ≫ i).left ≫ π.left := by
    calc
      _ = a.left ≫ y.left := hCartesian.w.symm
      _ = a.left ≫ (i ≫ π).left := by rw [h]
      _ = _ := (Category.assoc a.left i.left π.left).symm
  let g₀ : U.left ⟶ M := pullback.lift (f := q.left) (g := π.left) j.left (a ≫ i).left hComm
  have hgf : g₀ ≫ pullback.fst q.left π.left = j.left := pullback.lift_fst _ _ _
  have hgs : g₀ ≫ pullback.snd q.left π.left = (a ≫ i).left := pullback.lift_snd _ _ _
  let g : U ⟶ B := Over.homMk g₀ (by
    change g₀ ≫ pullback.fst q.left π.left ≫ R.toOver.hom = _
    rw [← Category.assoc, hgf]
    exact j.w)
  have hMarked : IsPullback g₀ a.left p₂.left i.left := by
    apply IsPullback.of_right (h₁₂ := p₁.left) (h₂₂ := π.left)
    · change IsPullback (g₀ ≫ pullback.fst q.left π.left) a.left q.left (i.left ≫ π.left)
      rw [hgf, ← Over.comp_left, h]
      exact hCartesian.flip
    · exact hgs
    · exact IsPullback.of_hasPullback q.left π.left
  have hMarkedSource : IsPullback (𝟙 U.left) g₀ j.left p₁.left := by
    apply IsPullback.of_isLimit' ⟨by rw [Category.id_comp]; exact hgf.symm⟩
    apply PullbackCone.isLimitAux'
    intro s
    have h₁ : s.fst ≫ (𝟙 U.left) = s.fst := Category.comp_id _
    have he : s.snd ≫ pullback.snd q.left π.left ≫ π.left = s.fst ≫ a.left ≫ y.left := by
      calc
        _ = (s.snd ≫ p₁.left) ≫ q.left := by
          change _ = (s.snd ≫ pullback.fst q.left π.left) ≫ q.left
          rw [Category.assoc, pullback.condition]
        _ = (s.fst ≫ j.left) ≫ q.left := by rw [s.condition]
        _ = _ := by rw [Category.assoc, ← hCartesian.w]
    let w := hTarget.lift (s.fst ≫ a.left) (s.snd ≫ pullback.snd q.left π.left)
      (by simpa only [Category.assoc] using he.symm)
    have hw : w = s.fst ≫ a.left := by
      simpa only [Category.comp_id] using hTarget.lift_fst (s.fst ≫ a.left) (s.snd ≫ pullback.snd q.left π.left)
        (by simpa only [Category.assoc] using he.symm)
    have hw' : (s.fst ≫ a.left) ≫ i.left = s.snd ≫ pullback.snd q.left π.left := by
      rw [← hw]
      exact hTarget.lift_snd (s.fst ≫ a.left) (s.snd ≫ pullback.snd q.left π.left)
        (by simpa only [Category.assoc] using he.symm)
    refine ⟨s.fst, h₁, ?_, fun hm _ => (Category.comp_id _).symm.trans hm⟩
    change s.fst ≫ g₀ = s.snd
    apply pullback.hom_ext
    · rw [Category.assoc, hgf]
      exact s.condition
    · rw [Category.assoc, hgs]
      exact (Category.assoc _ _ _).symm.trans hw'
  let : IsOpenImmersion g₀ :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hMarked.flip inferInstance
  let : IsImmersion g.left := inferInstanceAs (IsImmersion g₀)
  let : QuasiCompact g.left := inferInstance
  let e := pullback.congrHom q.w π.w
  let m : M ⟶ (R.toOver ⊗ W.toOver).left := pullback.mapDesc q.left π.left Y.hom ≫ e.hom
  have hmf : m ≫ pullback.fst R.toOver.hom W.toOver.hom = pullback.fst q.left π.left := by
    simp [m, e, pullback.mapDesc]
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
  obtain ⟨D, b, k, hb, hk, hk₀, hSource⟩ := resolveImagePreservingSource g P'
  let : IsProper b.left := hb
  let : IsProper p₁.left := inferInstanceAs (IsProper (pullback.fst q.left π.left))
  let : IsProper p₂.left := inferInstanceAs (IsProper (pullback.snd q.left π.left))
  let f := b ≫ p₂
  let r := b ≫ p₁
  refine ⟨D, f, r, k, ?_, ?_, hk, ?_, ?_, ?_, ?_, ?_⟩
  · change IsProper (b.left ≫ p₂.left)
    infer_instance
  · change IsProper (b.left ≫ p₁.left)
    infer_instance
  · rw [← Category.assoc, hk₀]
    exact Over.OverMorphism.ext hgf
  · apply Over.OverMorphism.ext
    change (b.left ≫ pullback.fst q.left π.left) ≫ q.left =
      (b.left ≫ pullback.snd q.left π.left) ≫ π.left
    rw [Category.assoc, Category.assoc, pullback.condition]
  · rw [← Category.assoc, hk₀]
    exact Over.OverMorphism.ext hgs
  · change IsPullback a.left k.left i.left (b.left ≫ p₂.left)
    simpa only [Category.id_comp] using (hSource.paste_horiz hMarked.flip)
  · change IsPullback (𝟙 U.left) k.left j.left (b.left ≫ p₁.left)
    simpa only [Category.id_comp] using (hSource.paste_horiz hMarkedSource)

private abbrev U (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev V (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)

/-- The compact comparison can use any smooth projective quotient
model that preserves the marked affine chart. -/
theorem exists_gaussianMarkedResolvedComparison_over
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (W : Vty) (π : W.toOver ⟶ gaussianWeierstrassProjective p) (v : V p ⟶ W.toOver)
    (hπ : IsProper π.left) (hv : IsOpenImmersion v.left)
    (h : v ≫ π = gaussianWeierstrassProjectiveOpen p)
    (hTarget : IsPullback (𝟙 (V p).left) v.left (gaussianWeierstrassProjectiveOpen p).left π.left) :
    ∃ (D : Vty) (f : D.toOver ⟶ W.toOver) (b : D.toOver ⟶ gaussianCompactProductScheme p hp)
      (u : U p ⟶ D.toOver),
      IsProper f.left ∧ IsProper b.left ∧ IsOpenImmersion u.left ∧
      u ≫ f = gaussianWeierstrassOpenMap p ≫ v ∧
      u ≫ b = gaussianOrderedAffineChartOpen p hp ∧
      IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left ∧
      IsPullback (𝟙 (U p).left) u.left (gaussianOrderedAffineChartOpen p hp).left b.left ∧
      f.left (genericPoint D.carrier) = genericPoint W.carrier ∧
      f.left.residueDegree (genericPoint D.carrier) = 1536 ∧
      (∀ (m n : ℕ) (hD : m + n = 2 * D.complexDimension) (hW : m + n = 2 * W.complexDimension)
        (α : W.rationalCohomology m),
        Mumford.Betti.pushforward f m m n hD hW (Mumford.Betti.pullback f m α) = (1536 : ℚ) • α) := by
  let Y := gaussianWeierstrassProjective p
  let y := gaussianWeierstrassProjectiveOpen p
  let a := gaussianWeierstrassOpenMap p
  let : IsIntegral Y.left := gaussianWeierstrassProjective_isIntegral p
  let : IsProper Y.hom := gaussianWeierstrassProjective_isProper p
  let : IsOpenImmersion y.left := gaussianWeierstrassProjectiveOpen_isOpenImmersion p
  obtain ⟨R, c, q, j, hc, hq, hj, _, hjc, _, hCartesian₁, hCart⟩ :=
    exists_gaussianWeierstrassSmoothComparison p hp
  let : IsProper q.left := hq
  let : IsProper π.left := hπ
  let : IsOpenImmersion v.left := hv
  let : IsIntegral (U p).left := gaussianOrderedAffine_isIntegral p hp
  let : Smooth (U p).hom := gaussianOrderedAffine_smooth p
  let : IsOpenImmersion j.left := hj
  let : IsNoetherian R.carrier := R.presentation.projective.isNoetherian
  let : NoetherianSpace R.toOver.left := inferInstanceAs (NoetherianSpace R.carrier)
  let : NoetherianSpace (U p).left := j.left.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  obtain ⟨D, f, r, u, hf, hr, hu, hur, _, huf, hPull, hCartesian₂⟩ :=
    liftMarkedComparison R W q π a j v y h hCart hTarget
  let g := gaussianCompactGraphToProduct p hp
  let b := r ≫ c ≫ g
  let : IsProper r.left := hr
  let : IsProper c.left := hc
  let : IsProper g.left := gaussianCompactGraphToProduct_isProper p hp
  have hb : IsProper b.left := by
    change IsProper (r.left ≫ c.left ≫ g.left)
    infer_instance
  have hub : u ≫ b = gaussianOrderedAffineChartOpen p hp := by
    rw [show u ≫ b = ((u ≫ r) ≫ c) ≫ g by simp [b, Category.assoc],
      hur, hjc, gaussianAffineGraphOpen_toProduct]
  have hCart_b : IsPullback (𝟙 (U p).left) u.left
      (gaussianOrderedAffineChartOpen p hp).left b.left := by
    have h₀ := hCartesian₂.paste_horiz (hCartesian₁.paste_horiz (gaussianAffineGraphOpen_isPullback p hp))
    simpa only [Category.id_comp, b, Over.comp_left, g] using h₀
  let : IsIntegral D.toOver.left := inferInstanceAs (IsIntegral D.carrier)
  let : IsIntegral W.toOver.left := inferInstanceAs (IsIntegral W.carrier)
  let : IsIntegral (V p).left := inferInstanceAs (IsIntegral (Spec (.of (WeierstrassOpenRing p))))
  let : IsOpenImmersion u.left := hu
  let huf' := congrArg Over.Hom.left huf
  have hGen : f.left (genericPoint D.carrier) = genericPoint W.carrier := by
    have he := congrArg (fun h : (U p).left ⟶ W.carrier => h (genericPoint (U p).left)) huf'
    change f.left (u.left (genericPoint (U p).left)) =
      v.left ((gaussianWeierstrassOpenMap p).left (genericPoint (U p).left)) at he
    rw [genericPoint_eq_of_isOpenImmersion u.left, gaussianWeierstrassOpenMap_genericPoint p hp,
      genericPoint_eq_of_isOpenImmersion v.left] at he
    exact he
  have hDeg : f.left.residueDegree (genericPoint D.carrier) = 1536 := by
    have he := congrArg (fun h : (U p).left ⟶ W.carrier => h.residueDegree (genericPoint (U p).left)) huf'
    change (u.left ≫ f.left).residueDegree (genericPoint (U p).left) =
      ((gaussianWeierstrassOpenMap p).left ≫ v.left).residueDegree (genericPoint (U p).left) at he
    rw [ResidueDegree.Construction.residueDegree_pre_immersion,
      genericPoint_eq_of_isOpenImmersion u.left,
      ResidueDegree.Construction.residueDegree_post_immersion] at he
    exact he.trans (gaussianWeierstrassOpenMap_residueDegree p hp)
  refine ⟨D, f, b, u, hf, hb, hu, huf, hub, hPull, hCart_b, hGen, hDeg, ?_⟩
  intro m n hD hW α
  rw [Mumford.Betti.pushforward_pullback_of_genericPoint f hf hGen m n hD hW, hDeg]
  rfl

theorem exists_gaussianMarkedQuotient (p : IncidenceIndex → ℂ) :
    ∃ (W : Vty) (π : W.toOver ⟶ gaussianWeierstrassProjective p) (v : V p ⟶ W.toOver),
      IsProper π.left ∧ IsOpenImmersion v.left ∧ v ≫ π = gaussianWeierstrassProjectiveOpen p ∧
        IsPullback (𝟙 (V p).left) v.left (gaussianWeierstrassProjectiveOpen p).left π.left := by
  let Y := gaussianWeierstrassProjective p
  let y := gaussianWeierstrassProjectiveOpen p
  let : IsIntegral Y.left := gaussianWeierstrassProjective_isIntegral p
  let : IsOpenImmersion y.left := gaussianWeierstrassProjectiveOpen_isOpenImmersion p
  let : Smooth (V p).hom := gaussianWeierstrassOpen_smooth p
  obtain ⟨P⟩ := gaussianWeierstrassProjective_projective p
  exact resolveAlongSmoothChart y P

/-- Both smooth projective models carry the actual marked affine charts.
The compact comparison is Cartesian over the entire marked target. -/
theorem exists_gaussianMarkedResolvedComparison
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃ (D W : Vty) (f : D.toOver ⟶ W.toOver) (b : D.toOver ⟶ gaussianCompactProductScheme p hp)
      (π : W.toOver ⟶ gaussianWeierstrassProjective p)
      (u : U p ⟶ D.toOver) (v : V p ⟶ W.toOver),
      IsProper f.left ∧ IsProper b.left ∧ IsProper π.left ∧ IsOpenImmersion u.left ∧ IsOpenImmersion v.left ∧
      v ≫ π = gaussianWeierstrassProjectiveOpen p ∧
      u ≫ f = gaussianWeierstrassOpenMap p ≫ v ∧
      u ≫ b = gaussianOrderedAffineChartOpen p hp ∧
      IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left ∧
      IsPullback (𝟙 (U p).left) u.left (gaussianOrderedAffineChartOpen p hp).left b.left ∧
      IsPullback (𝟙 (V p).left) v.left (gaussianWeierstrassProjectiveOpen p).left π.left ∧
      f.left (genericPoint D.carrier) = genericPoint W.carrier ∧
      f.left.residueDegree (genericPoint D.carrier) = 1536 ∧
      (∀ (m n : ℕ) (hD : m + n = 2 * D.complexDimension) (hW : m + n = 2 * W.complexDimension)
        (α : W.rationalCohomology m),
        Mumford.Betti.pushforward f m m n hD hW (Mumford.Betti.pullback f m α) = (1536 : ℚ) • α) := by
  obtain ⟨W, π, v, hπ, hv, h, hTarget⟩ := exists_gaussianMarkedQuotient p
  obtain ⟨D,f,b,u,hf,hb,hu,huf,hub,hPull,hCart_b,hGen,hDeg,hTrace⟩ :=
    exists_gaussianMarkedResolvedComparison_over p hp W π v hπ hv h hTarget
  exact ⟨D,W,f,b,π,u,v,hf,hb,hπ,hu,hv,h,huf,hub,hPull,hCart_b,hTarget,hGen,hDeg,hTrace⟩

#print axioms exists_gaussianMarkedResolvedComparison_over
#print axioms exists_gaussianMarkedResolvedComparison

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
