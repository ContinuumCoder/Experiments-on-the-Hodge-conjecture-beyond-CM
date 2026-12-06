import MumfordUpstream.GaussianWeierstrassResolvedTransfer
import MumfordUpstream.ProjectiveCommonMarkedResolution

/-! A common resolution of two projective models by resolving the
scheme image of the graph of their common smooth open. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open OAI.AlgebraicGeometry
open MumfordUpstream.GaussianWeierstrassGraphComparison
open scoped MonoidalCategory AlgebraicGeometry

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (X : CS) := Foundations.Scheme.SmoothProjective.ProjectivePresentation X.left X.hom

private theorem graphImage_isPullback {U C P X : Scheme} (g : U ⟶ P) (p : P ⟶ X)
    (i : U ⟶ X) [IsOpenImmersion i] [QuasiCompact g] [IsImmersion g]
    (a : U ⟶ C) [IsClosedImmersion a] (c : C ⟶ P) [IsOpenImmersion c]
    (hg : g = a ≫ c) (hp : g ≫ p = i) (hc : range c = p ⁻¹' range i) :
    IsPullback (𝟙 U) g.toImage i (g.imageι ≫ p) := by
  have h := schemeImage_range_in_open g a c hg
  rw [hc, ← Set.preimage_comp] at h
  apply IsOpenImmersion.isPullback
  · rw [Category.id_comp, ← Category.assoc, Scheme.Hom.toImage_imageι, hp]
  · exact Opens.ext h.symm

private def markedGraph {U V W : CS} (i : U ⟶ V) (j : U ⟶ W) : U ⟶ V ⊗ W :=
  Over.homMk (pullback.lift i.left j.left (i.w.trans j.w.symm)) (by
    change pullback.lift i.left j.left (i.w.trans j.w.symm) ≫ pullback.fst V.hom W.hom ≫ V.hom = _
    rw [← Category.assoc, pullback.lift_fst, i.w])

private abbrev firstChart {U V W : CS} (i : U ⟶ V) :
    Limits.pullback U.hom W.hom ⟶ (V ⊗ W).left :=
  pullback.map U.hom W.hom V.hom W.hom i.left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans i.w.symm) (by simp)

private abbrev secondChart {U V W : CS} (j : U ⟶ W) :
    Limits.pullback V.hom U.hom ⟶ (V ⊗ W).left :=
  pullback.map V.hom U.hom V.hom W.hom (𝟙 _) j.left (𝟙 _)
    (by simp) ((Category.comp_id _).trans j.w.symm)

private def graphOverFirst {U W : CS} (j : U ⟶ W) : U.left ⟶ Limits.pullback U.hom W.hom :=
  pullback.lift (𝟙 U.left) j.left ((Category.id_comp _).trans j.w.symm)

private def graphOverSecond {U V : CS} (i : U ⟶ V) : U.left ⟶ Limits.pullback V.hom U.hom :=
  pullback.lift i.left (𝟙 U.left) (i.w.trans (Category.id_comp _).symm)

private theorem graphOverFirst_closed {U W : CS} (j : U ⟶ W) [IsSeparated W.hom] :
    IsClosedImmersion (graphOverFirst j) := by
  let e := pullback.congrHom j.w (rfl : W.hom = W.hom)
  let g := pullback.lift (𝟙 U.left) j.left (Category.id_comp (j.left ≫ W.hom))
  have h : graphOverFirst j = g ≫ e.hom := by
    apply pullback.hom_ext <;> simp [graphOverFirst, g, e]
  let : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion
    (pullback.lift (𝟙 U.left) j.left (Category.id_comp (j.left ≫ W.hom))))
  rw [h]
  infer_instance

private theorem graphOverSecond_closed {U V : CS} (i : U ⟶ V) [IsSeparated V.hom] :
    IsClosedImmersion (graphOverSecond i) := by
  let e := pullbackSymmetry (i.left ≫ V.hom) V.hom ≪≫ pullback.congrHom (rfl : V.hom = V.hom) i.w
  let g := pullback.lift (𝟙 U.left) i.left (Category.id_comp (i.left ≫ V.hom))
  have h : graphOverSecond i = g ≫ e.hom := by
    apply pullback.hom_ext <;> simp [graphOverSecond, g, e]
  let : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion
    (pullback.lift (𝟙 U.left) i.left (Category.id_comp (i.left ≫ V.hom))))
  rw [h]
  infer_instance

/-- The marked open pulls back from either projection of the resolved
graph. Projectivity here is provided by the two actual presentations. -/
theorem projectiveCommonResolutionFromOpenGraph {U V W : CS} (i : U ⟶ V) (j : U ⟶ W)
    (hI : IsIntegral U.left) (hSmooth : Smooth U.hom)
    (P : Presentation V) (Q : Presentation W)
    (hi : IsOpenImmersion i.left) (hj : IsOpenImmersion j.left) :
    ∃ (D : Variety) (u : U ⟶ D.toOver) (f : D.toOver ⟶ V) (g : D.toOver ⟶ W),
      IsOpenImmersion u.left ∧ IsProper f.left ∧ IsProper g.left ∧
      IsPullback (𝟙 U.left) u.left i.left f.left ∧ IsPullback (𝟙 U.left) u.left j.left g.left := by
  let T := V ⊗ W
  let g := markedGraph i j
  let p := pullback.fst V.hom W.hom
  let q := pullback.snd V.hom W.hom
  let c₁ := firstChart (W := W) i
  let c₂ := secondChart (V := V) j
  let a₁ := graphOverFirst j
  let a₂ := graphOverSecond i
  let : IsIntegral U.left := hI
  let : Smooth U.hom := hSmooth
  let : IsOpenImmersion i.left := hi
  let : IsOpenImmersion j.left := hj
  let : IsNoetherian V.left := P.isNoetherian
  let : NoetherianSpace U.left := i.left.isOpenEmbedding.isEmbedding.noetherianSpace
  let : IsProper V.hom := P.isProper
  let : IsProper W.hom := Q.isProper
  let : IsProper p := inferInstanceAs (IsProper (pullback.fst V.hom W.hom))
  let : IsProper q := inferInstanceAs (IsProper (pullback.snd V.hom W.hom))
  let : IsClosedImmersion a₁ := graphOverFirst_closed j
  let : IsClosedImmersion a₂ := graphOverSecond_closed i
  let : IsOpenImmersion c₁ := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    hi (inferInstance : IsOpenImmersion (𝟙 W.left)) i.w.symm (Category.id_comp W.hom).symm
  let : IsOpenImmersion c₂ := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion (𝟙 V.left)) hj (Category.id_comp V.hom).symm j.w.symm
  have hFact₁ : g.left = a₁ ≫ c₁ := by
    apply pullback.hom_ext <;> simp [g, markedGraph, a₁, c₁, graphOverFirst]
  have hFact₂ : g.left = a₂ ≫ c₂ := by
    apply pullback.hom_ext <;> simp [g, markedGraph, a₂, c₂, graphOverSecond]
  let : IsImmersion g.left := hFact₁.symm ▸ (inferInstance : IsImmersion (a₁ ≫ c₁))
  let : T.left.IsSeparated := by
    rw [Scheme.isSeparated_iff]
    change IsSeparated (terminal.from (Limits.pullback V.hom W.hom))
    rw [← terminal.comp_from (p ≫ V.hom)]
    infer_instance
  let : QuasiCompact g.left := inferInstance
  let Z := Over.mk (g.left.imageι ≫ T.hom)
  let vo : U ⟶ Z := Over.homMk g.left.toImage (by
    change g.left.toImage ≫ g.left.imageι ≫ T.hom = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, g.w])
  let PZ := Albanese.Construction.SegreClosed.tensorProjectivePresentation V W P Q
  let ZP : Presentation Z := ⟨PZ.ambientDimension, g.left.imageι ≫ PZ.embedding, by
    let : IsClosedImmersion PZ.embedding := PZ.closedImmersion
    infer_instance, by rw [Category.assoc, PZ.over_base]; rfl⟩
  let : IsImmersion vo.left := inferInstanceAs (IsImmersion g.left.toImage)
  let : QuasiCompact vo.left := inferInstanceAs (QuasiCompact g.left.toImage)
  obtain ⟨D, r, u, hr, hu, _, hR⟩ := resolveImagePreservingSource vo ZP
  have hP₁ : IsPullback (𝟙 U.left) vo.left i.left (g.left.imageι ≫ p) := by
    apply graphImage_isPullback g.left p i.left a₁ c₁ hFact₁
    · exact pullback.lift_fst _ _ _
    · have hRange := Scheme.Pullback.range_map U.hom W.hom V.hom W.hom i.left (𝟙 W.left)
        (𝟙 Foundations.Scheme.ProjectiveSpace.complexBase)
        ((Category.comp_id _).trans i.w.symm) (by simp)
      simpa [c₁, firstChart, p] using hRange
  have hP₂ : IsPullback (𝟙 U.left) vo.left j.left (g.left.imageι ≫ q) := by
    apply graphImage_isPullback g.left q j.left a₂ c₂ hFact₂
    · exact pullback.lift_snd _ _ _
    · have hRange := Scheme.Pullback.range_map V.hom U.hom V.hom W.hom (𝟙 V.left) j.left
        (𝟙 Foundations.Scheme.ProjectiveSpace.complexBase)
        (by simp) ((Category.comp_id _).trans j.w.symm)
      simpa [c₂, secondChart, q] using hRange
  let f₁ : D.toOver ⟶ V := Over.homMk (r.left ≫ g.left.imageι ≫ p) (by
    rw [Category.assoc, Category.assoc]
    exact r.w)
  let f₂ : D.toOver ⟶ W := Over.homMk (r.left ≫ g.left.imageι ≫ q) (by
    rw [Category.assoc, Category.assoc, ← pullback.condition]
    exact r.w)
  let : IsProper r.left := hr
  refine ⟨D, u, f₁, f₂, hu, ?_, ?_, ?_, ?_⟩
  · change IsProper (r.left ≫ g.left.imageι ≫ p)
    infer_instance
  · change IsProper (r.left ≫ g.left.imageι ≫ q)
    infer_instance
  · change IsPullback (𝟙 U.left) u.left i.left (r.left ≫ g.left.imageι ≫ p)
    simpa only [Category.id_comp] using hR.paste_horiz hP₁
  · change IsPullback (𝟙 U.left) u.left j.left (r.left ≫ g.left.imageι ≫ q)
    simpa only [Category.id_comp] using hR.paste_horiz hP₂

theorem projectiveCommonResolutionFromGraph {U V W : CS} (i : U ⟶ V) (j : U ⟶ W)
    (hI : IsIntegral U.left) (_hAffine : IsAffine U.left) (hSmooth : Smooth U.hom)
    (P : Presentation V) (Q : Presentation W)
    (hi : IsOpenImmersion i.left) (hj : IsOpenImmersion j.left) :
    ∃ (D : Variety) (u : U ⟶ D.toOver) (f : D.toOver ⟶ V) (g : D.toOver ⟶ W),
      IsOpenImmersion u.left ∧ IsProper f.left ∧ IsProper g.left ∧
      IsPullback (𝟙 U.left) u.left i.left f.left ∧ IsPullback (𝟙 U.left) u.left j.left g.left :=
  projectiveCommonResolutionFromOpenGraph i j hI hSmooth P Q hi hj

/-- A scheme-theoretic image of an equivariant morphism carries the ambient involution. -/
theorem image_lift_involution {U Y : Scheme} (g : U ⟶ Y) [QuasiCompact g]
    (s : U ⟶ U) (t : Y ⟶ Y) (ht : t ≫ t = 𝟙 Y) (h : s ≫ g = g ≫ t) :
    ∃ d : g.image ⟶ g.image,
      d ≫ g.imageι = g.imageι ≫ t ∧ g.toImage ≫ d = s ≫ g.toImage ∧ d ≫ d = 𝟙 _ := by
  have hk : g.ker ≤ (g ≫ t).ker := h ▸ s.le_ker_comp g
  have hk' : g.imageι.ker ≤ (g.imageι ≫ t).ker := by
    have he : g.imageι.ker = g.ker := Scheme.IdealSheafData.ker_subschemeι _
    rw [Scheme.Hom.ker_comp, he, ← Scheme.Hom.ker_comp]
    exact hk
  let d := IsClosedImmersion.lift g.imageι (g.imageι ≫ t) hk'
  have he : d ≫ g.imageι = g.imageι ≫ t := IsClosedImmersion.lift_fac _ _ _
  refine ⟨d,he,?_ ,?_⟩
  · apply (cancel_mono g.imageι).1
    rw [Category.assoc,he,← Category.assoc,Scheme.Hom.toImage_imageι,
      Category.assoc,Scheme.Hom.toImage_imageι,h]
  · apply (cancel_mono g.imageι).1
    rw [Category.id_comp,Category.assoc,he,← Category.assoc,he,Category.assoc,ht,Category.comp_id]

/-- Compactify a marked involution by taking the closed graph in two
copies of a chosen projective compactification. The marked open is the
actual inverse image of the original open under the first projection. -/
theorem exists_equivariantProjectiveMarkedGraph {U Y : CS} (i : U ⟶ Y) (s : U ⟶ U)
    (hU : IsIntegral U.left) (P' : Presentation Y)
    (hi : IsOpenImmersion i.left) (hs : s ≫ s = 𝟙 _) :
    ∃ (Z : CS) (v : U ⟶ Z) (π : Z ⟶ Y) (d : Z ⟶ Z),
      IsIntegral Z.left ∧ Nonempty (Presentation Z) ∧ IsOpenImmersion v.left ∧ IsProper π.left ∧
      v ≫ π = i ∧ IsPullback (𝟙 U.left) v.left i.left π.left ∧
      d ≫ d = 𝟙 _ ∧ v ≫ d = s ≫ v := by
  let : IsIntegral U.left := hU
  let : IsOpenImmersion i.left := hi
  let : IsProper Y.hom := P'.isProper
  let : IsNoetherian Y.left := P'.isNoetherian
  let T := Y ⊗ Y
  let p := pullback.fst Y.hom Y.hom
  let q := pullback.snd Y.hom Y.hom
  let g := markedGraph i (s ≫ i)
  let a := graphOverFirst (s ≫ i)
  let c := firstChart (W := Y) i
  let t := (pullbackSymmetry Y.hom Y.hom).hom
  let : IsProper p := inferInstanceAs (IsProper (pullback.fst Y.hom Y.hom))
  let : IsClosedImmersion a := graphOverFirst_closed (s ≫ i)
  let : IsOpenImmersion c := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    hi (inferInstance : IsOpenImmersion (𝟙 Y.left)) i.w.symm (Category.id_comp Y.hom).symm
  have hFact : g.left = a ≫ c := by
    apply pullback.hom_ext <;> simp [g, markedGraph, a, c, graphOverFirst]
  let : IsImmersion g.left := hFact.symm ▸ (inferInstance : IsImmersion (a ≫ c))
  let : T.left.IsSeparated := by
    rw [Scheme.isSeparated_iff]
    change IsSeparated (terminal.from (Limits.pullback Y.hom Y.hom))
    rw [← terminal.comp_from (p ≫ Y.hom)]
    infer_instance
  let : NoetherianSpace U.left := i.left.isOpenEmbedding.isEmbedding.noetherianSpace
  let : QuasiCompact g.left := inferInstance
  have hG₁ : g.left ≫ p = i.left := pullback.lift_fst _ _ _
  have hG₂ : g.left ≫ q = (s ≫ i).left := pullback.lift_snd _ _ _
  have ht₁ : t ≫ p = q := pullbackSymmetry_hom_comp_fst _ _
  have ht₂ : t ≫ q = p := pullbackSymmetry_hom_comp_snd _ _
  have ht : t ≫ t = 𝟙 _ := by
    apply pullback.hom_ext
    · change (t ≫ t) ≫ p = 𝟙 _ ≫ p
      rw [Category.assoc,ht₁,ht₂,Category.id_comp]
    · change (t ≫ t) ≫ q = 𝟙 _ ≫ q
      rw [Category.assoc,ht₂,ht₁,Category.id_comp]
  have hs' : s.left ≫ s.left = 𝟙 U.left := congrArg Over.Hom.left hs
  have he : s.left ≫ g.left = g.left ≫ t := by
    apply pullback.hom_ext
    · change (s.left ≫ g.left) ≫ p = (g.left ≫ t) ≫ p
      rw [Category.assoc,hG₁,Category.assoc,ht₁,hG₂]
      rfl
    · change (s.left ≫ g.left) ≫ q = (g.left ≫ t) ≫ q
      rw [Category.assoc,hG₂,Category.assoc,ht₂,hG₁]
      change s.left ≫ s.left ≫ i.left = i.left
      rw [← Category.assoc,hs',Category.id_comp]
  obtain ⟨d,hd,hOpenD,hD₂⟩ := image_lift_involution g.left s.left t ht he
  let Z := Over.mk (g.left.imageι ≫ p ≫ Y.hom)
  let π : Z ⟶ Y := Over.homMk (g.left.imageι ≫ p) (Category.assoc _ _ _)
  let v : U ⟶ Z := Over.homMk g.left.toImage (by
    change g.left.toImage ≫ g.left.imageι ≫ p ≫ Y.hom = U.hom
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,← Category.assoc,hG₁]
    exact i.w)
  let d' : Z ⟶ Z := Over.homMk d (by
    change d ≫ g.left.imageι ≫ p ≫ Y.hom = g.left.imageι ≫ p ≫ Y.hom
    rw [← Category.assoc,hd,Category.assoc,← Category.assoc t,ht₁,pullback.condition])
  let A := Albanese.Construction.SegreClosed.tensorProjectivePresentation Y Y P' P'
  let ZP : Presentation Z := ⟨A.ambientDimension, g.left.imageι ≫ A.embedding, by
    let : IsClosedImmersion A.embedding := A.closedImmersion
    infer_instance, by rw [Category.assoc,A.over_base]; rfl⟩
  have hPull : IsPullback (𝟙 U.left) v.left i.left π.left := by
    apply graphImage_isPullback g.left p i.left a c hFact hG₁
    have hR := Scheme.Pullback.range_map U.hom Y.hom Y.hom Y.hom i.left (𝟙 Y.left)
      (𝟙 Foundations.Scheme.ProjectiveSpace.complexBase)
      ((Category.comp_id _).trans i.w.symm) (by simp)
    simpa [c,firstChart,p] using hR
  refine ⟨Z,v,π,d',?_,⟨ZP⟩,?_,?_,?_,hPull,?_,?_⟩
  · exact Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral g.left
  · change IsOpenImmersion g.left.toImage
    infer_instance
  · change IsProper (g.left.imageι ≫ p)
    infer_instance
  · apply Over.OverMorphism.ext
    change g.left.toImage ≫ g.left.imageι ≫ p = i.left
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,hG₁]
  · exact Over.OverMorphism.ext hD₂
  · exact Over.OverMorphism.ext hOpenD

/-- The graph of a regular projective involution gives a closed
equivariant embedding into a smooth projective product. -/
theorem exists_equivariantClosedEmbeddingIntoSmoothProduct {Z : CS}
    (P : Presentation Z) (s : Z ⟶ Z) (hs : s ≫ s = 𝟙 Z) :
    ∃ (A : CS) (i : Z ⟶ A) (t : A ⟶ A), IsIntegral A.left ∧ Smooth A.hom ∧
      Nonempty (Presentation A) ∧ IsClosedImmersion i.left ∧
      t ≫ t = 𝟙 A ∧ i ≫ t = s ≫ i := by
  let n := P.ambientDimension
  let L : Variety := ⟨{
    carrier := Foundations.Scheme.ProjectiveSpace.projectiveSpace n
    structureMap := Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase n
    projective := Resolution.Blowups.GlobalBlowup.Projectivity.Construction.identityProjectivePresentation n
    smooth := ComplexGroups.HolomorphicAlgebraicity.ProjectiveSmoothTo.Constructions.ProjectiveSmooth.smooth_projectiveSpaceToBase n },
    ComplexGroups.HolomorphicAlgebraicity.ProjectiveSmoothTo.Constructions.ProjectiveSmooth.isIntegral_projectiveSpace n⟩
  let : IsProper L.toOver.hom := L.presentation.projective.isProper
  let e : Z ⟶ L.toOver := Over.homMk P.embedding P.over_base
  let A := L.toOver ⊗ L.toOver
  let p := pullback.fst L.toOver.hom L.toOver.hom
  let q := pullback.snd L.toOver.hom L.toOver.hom
  let t := (pullbackSymmetry L.toOver.hom L.toOver.hom).hom
  let t' : A ⟶ A := Over.homMk t (by
    change t ≫ p ≫ L.toOver.hom = p ≫ L.toOver.hom
    rw [← Category.assoc,pullbackSymmetry_hom_comp_fst,pullback.condition])
  let g := markedGraph e (s ≫ e)
  let a := graphOverFirst (s ≫ e)
  let c := firstChart (W := L.toOver) e
  let : IsClosedImmersion e.left := P.closedImmersion
  let : IsClosedImmersion a := graphOverFirst_closed (s ≫ e)
  let : IsClosedImmersion c := MorphismProperty.pullbackMap (P := @IsClosedImmersion)
    (inferInstance : IsClosedImmersion e.left) (inferInstance : IsClosedImmersion (𝟙 L.carrier))
    e.w.symm (Category.id_comp L.toOver.hom).symm
  have hFact : g.left = a ≫ c := by
    apply pullback.hom_ext
    · change g.left ≫ p = (a ≫ c) ≫ p
      simp [g,markedGraph,a,c,graphOverFirst,firstChart,p]
    · change g.left ≫ q = (a ≫ c) ≫ q
      simp [g,markedGraph,a,c,graphOverFirst,firstChart,q]
  let : IsClosedImmersion g.left := hFact.symm ▸ (inferInstance : IsClosedImmersion (a ≫ c))
  have hG₁ : g.left ≫ p = e.left := pullback.lift_fst _ _ _
  have hG₂ : g.left ≫ q = (s ≫ e).left := pullback.lift_snd _ _ _
  have ht₁ : t ≫ p = q := pullbackSymmetry_hom_comp_fst _ _
  have ht₂ : t ≫ q = p := pullbackSymmetry_hom_comp_snd _ _
  have ht : t ≫ t = 𝟙 _ := by
    apply pullback.hom_ext
    · change (t ≫ t) ≫ p = 𝟙 _ ≫ p
      rw [Category.assoc,ht₁,ht₂,Category.id_comp]
    · change (t ≫ t) ≫ q = 𝟙 _ ≫ q
      rw [Category.assoc,ht₂,ht₁,Category.id_comp]
  have hs' : s.left ≫ s.left = 𝟙 Z.left := congrArg Over.Hom.left hs
  have he : g.left ≫ t = s.left ≫ g.left := by
    apply pullback.hom_ext
    · change (g.left ≫ t) ≫ p = (s.left ≫ g.left) ≫ p
      rw [Category.assoc,ht₁,hG₂,Category.assoc,hG₁]
      rfl
    · change (g.left ≫ t) ≫ q = (s.left ≫ g.left) ≫ q
      rw [Category.assoc,ht₂,hG₁,Category.assoc,hG₂]
      change e.left = s.left ≫ s.left ≫ e.left
      rw [← Category.assoc,hs',Category.id_comp]
  let V := Albanese.Construction.SegreClosed.tensorIntegralProjectiveVariety L L
  exact ⟨A,g,t',V.property,V.presentation.smooth,⟨V.presentation.projective⟩,inferInstance,
    Over.OverMorphism.ext ht,Over.OverMorphism.ext he⟩

#print axioms projectiveCommonResolutionFromOpenGraph
#print axioms projectiveCommonResolutionFromGraph
#print axioms exists_equivariantProjectiveMarkedGraph
#print axioms image_lift_involution
#print axioms exists_equivariantClosedEmbeddingIntoSmoothProduct

end

end Mumford.Betti
