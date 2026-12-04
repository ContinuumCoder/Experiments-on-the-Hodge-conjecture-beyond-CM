import MumfordUpstream.GaussianHilbertSheet
import MumfordUpstream.GaussianRestrictedSchemePoints
import MumfordUpstream.GaussianPrincipalProductChartRestriction

/-! The affine model used by the Hilbert scheme and the compact model
used for Leray define the same analytic family on a principal open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Polynomial
open Mumford.Cubic MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev B := compactPeriodParameterLine
abbrev gaussianAffineParameterLine := affineSchemeOver ℂ ℂ[X]
private abbrev A := gaussianAffineParameterLine
private abbrev j := finiteParameterChartOver

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])

abbrev gaussianAffineFamily := Over.mk ((gaussianFiniteFamily Y).hom ≫ A.hom)

abbrev gaussianAffineParameter : gaussianAffineFamily Y ⟶ A :=
  Over.homMk (gaussianFiniteFamily Y).hom rfl

def gaussianAffineFamilyInclusion : gaussianAffineFamily Y ⟶ Y.W.toOver :=
  Over.homMk (pullback.fst Y.parameter.left j.left) (by
    change pullback.fst Y.parameter.left j.left ≫ Y.W.toOver.hom =
      pullback.snd Y.parameter.left j.left ≫ A.hom
    rw [← Y.parameter.w,← Category.assoc,pullback.condition,Category.assoc,j.w])

instance : IsOpenImmersion (gaussianAffineFamilyInclusion Y).left := by
  let : IsOpenImmersion j.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  exact inferInstanceAs (IsOpenImmersion (pullback.fst Y.parameter.left j.left))

theorem gaussianAffineParameter_square :
    gaussianAffineFamilyInclusion Y ≫ Y.parameter = gaussianAffineParameter Y ≫ j := by
  apply Over.OverMorphism.ext
  exact pullback.condition

abbrev gaussianAffineBaseOpen := schemeAnalyticOpen A (PrimeSpectrum.basicOpen g)
private abbrev UA := gaussianAffineBaseOpen g
private abbrev UB := gaussianPrincipalAnalyticParameter g
abbrev gaussianAffineTotalOpen := schemeAnalyticOpen (gaussianAffineFamily Y)
  ((gaussianAffineParameter Y).left ⁻¹ᵁ PrimeSpectrum.basicOpen g)
private abbrev XA := gaussianAffineTotalOpen Y g
private abbrev XB := gaussianPrincipalTotalOpen Y g

private theorem affineParameterOpen_image :
    schemeComplexPoints.map j '' (UA g : Set (schemeComplexPoints A)) = UB g := by
  let U : A.left.Opens := PrimeSpectrum.basicOpen g
  let k := openSchemeInclusion A U
  let u := hilbertCoverBaseInclusion U
  let e : openSchemeOver A U ≅ hilbertCoverBase U := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (U.ι ≫ finiteParameterChartOver.left ≫ B.hom) = U.ι ≫ A.hom
    rw [Category.id_comp,finiteParameterChartOver.w])
  have hComp : e.hom ≫ u = k ≫ j := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (U.ι ≫ j.left) = U.ι ≫ j.left
    exact Category.id_comp _
  have hK : range (schemeComplexPoints.map k) = (UA g : Set (schemeComplexPoints A)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    change schemeComplexPoints.underlying ⁻¹' range U.ι =
      schemeComplexPoints.underlying ⁻¹' (U : Set A.left)
    rw [Scheme.Opens.range_ι]
  have h := hilbertCoverBaseInclusion_pointRange g
  change range (schemeComplexPoints.map u) = _ at h
  rw [← h]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := hK.symm ▸ hx
    refine ⟨schemeComplexPoints.map e.hom z,?_⟩
    rw [← schemeComplexPoints.map_comp,hComp,schemeComplexPoints.map_comp]
  · rintro ⟨z,rfl⟩
    let t := schemeComplexPoints.map e.inv z
    have he : schemeComplexPoints.map e.hom t = z := by
      change schemeComplexPoints.map e.hom (schemeComplexPoints.map e.inv z) = z
      rw [← schemeComplexPoints.map_comp,e.inv_hom_id,schemeComplexPoints.map_id]
    refine ⟨schemeComplexPoints.map k t,hK ▸ Set.mem_range_self t,?_⟩
    rw [← schemeComplexPoints.map_comp,← hComp,schemeComplexPoints.map_comp,he]

private def openHomeomorph {X Z : TopCat.{0}} (j : X ⟶ Z) (hj : Topology.IsOpenEmbedding j)
    (U : Opens X) (V : Opens Z) (h : j '' (U : Set X) = (V : Set Z)) : U ≃ₜ V := by
  have hE : Topology.IsEmbedding (fun x : U => j x.val) :=
    hj.isEmbedding.comp U.isOpenEmbedding.isEmbedding
  have hr : range (fun x : U => j x.val) = (V : Set Z) := by
    rw [← h]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  exact hE.toHomeomorph.trans (Homeomorph.setCongr hr)

private theorem openHomeomorph_val {X Z : TopCat.{0}} (j : X ⟶ Z) (hj : Topology.IsOpenEmbedding j)
    (U : Opens X) (V : Opens Z) (h : j '' (U : Set X) = (V : Set Z)) (x : U) :
    (openHomeomorph j hj U V h x).val = j x.val := rfl

/-- Analytic complex points of the original affine parameter open
identified with the same open in the projective parameter line. -/
def gaussianAffineBaseOpenHomeomorph : UA g ≃ₜ UB g := by
  let : IsOpenImmersion j.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  exact openHomeomorph (schemeComplexPointsFunctor.map j)
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j) (UA g) (UB g) (affineParameterOpen_image g)

theorem gaussianAffineBaseOpenHomeomorph_val (x : UA g) :
    (gaussianAffineBaseOpenHomeomorph g x).val = schemeComplexPoints.map j x.val := rfl

theorem gaussianAffinePoint_mem_open_of_projective_mem (x : schemeComplexPoints A)
    (hx : schemeComplexPoints.map j x ∈ UB g) : x ∈ UA g := by
  have hJ : Function.Injective (schemeComplexPoints.map j) := by
    let : IsOpenImmersion j.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
    exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).injective
  change schemeComplexPoints.map j x ∈ (UB g : Set (schemeComplexPoints B)) at hx
  rw [← affineParameterOpen_image g] at hx
  obtain ⟨y,hy,he⟩ := hx
  exact hJ he ▸ hy

private theorem affineTotalOpen_image :
    schemeComplexPoints.map (gaussianAffineFamilyInclusion Y) '' (XA Y g : Set _) =
      {x : schemeComplexPoints Y.W.toOver | x ∈ XB Y g} := by
  have hA := affineParameterOpen_image g
  let f := gaussianAffineParameter Y
  let u := gaussianAffineFamilyInclusion Y
  let v := Y.parameter
  have hCartesian : IsPullback f.left u.left j.left v.left :=
    (IsPullback.of_hasPullback v.left j.left).flip
  have hr := complexPoint_range_eq_preimage_of_pullback f u j v hCartesian
  have hj : Function.Injective (schemeComplexPoints.map j) := by
    let : IsOpenImmersion j.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
    exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).injective
  have hF (x : schemeComplexPoints (gaussianAffineFamily Y)) :
      schemeComplexPoints.map v (schemeComplexPoints.map u x) =
        schemeComplexPoints.map j (schemeComplexPoints.map f x) := by
    rw [← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,gaussianAffineParameter_square]
  have hX : (XA Y g : Set (schemeComplexPoints (gaussianAffineFamily Y))) =
      schemeComplexPoints.map f ⁻¹' (UA g : Set (schemeComplexPoints A)) := by
    rw [schemeAnalyticOpen_preimage]
  rw [hX]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change schemeComplexPoints.map v (schemeComplexPoints.map u x) ∈ UB g
    rw [hF]
    change schemeComplexPoints.map j (schemeComplexPoints.map f x) ∈ (UB g : Set (schemeComplexPoints B))
    rw [← hA]
    exact ⟨_,hx,rfl⟩
  · intro hy
    change schemeComplexPoints.map v y ∈ UB g at hy
    obtain ⟨a,ha,hay⟩ := (show schemeComplexPoints.map v y ∈
      schemeComplexPoints.map j '' (UA g : Set (schemeComplexPoints A)) from hA.symm ▸ hy)
    have hy' : y ∈ range (schemeComplexPoints.map u) := hr.symm ▸ ⟨a,hay⟩
    obtain ⟨x,rfl⟩ := hy'
    refine ⟨x,?_,rfl⟩
    have he : a = schemeComplexPoints.map f x := hj (hay.trans (hF x))
    change schemeComplexPoints.map f x ∈ (UA g : Set (schemeComplexPoints A))
    rwa [← he]

/-- On the total space this identifies the Hilbert ambient model
with the literal open of the compact Gaussian family. -/
def gaussianAffineTotalOpenHomeomorph : XA Y g ≃ₜ XB Y g :=
  openHomeomorph (schemeComplexPointsFunctor.map (gaussianAffineFamilyInclusion Y))
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (gaussianAffineFamilyInclusion Y))
    (XA Y g) (XB Y g) (affineTotalOpen_image Y g)

theorem gaussianAffineTotalOpenHomeomorph_val (x : XA Y g) :
    (gaussianAffineTotalOpenHomeomorph Y g x).val =
      schemeComplexPoints.map (gaussianAffineFamilyInclusion Y) x.val := rfl

def gaussianAffineOpenParameterMap : TopCat.of (XA Y g) ⟶ TopCat.of (UA g) := by
  have hMem (x : XA Y g) : schemeComplexPoints.map (gaussianAffineParameter Y) x.val ∈ UA g := x.property
  exact TopCat.ofHom ⟨fun x => ⟨schemeComplexPoints.map (gaussianAffineParameter Y) x.val,hMem x⟩,
    ((schemeComplexPointsFunctor.map (gaussianAffineParameter Y)).hom.continuous.comp continuous_subtype_val).subtype_mk hMem⟩

theorem gaussianAffineOpenParameterMap_compatibility (x : XA Y g) :
    gaussianAffineBaseOpenHomeomorph g (gaussianAffineOpenParameterMap Y g x) =
      gaussianPrincipalRestrictedMap Y g (gaussianAffineTotalOpenHomeomorph Y g x) := by
  apply Subtype.ext
  change schemeComplexPoints.map j (schemeComplexPoints.map (gaussianAffineParameter Y) x.val) =
    schemeComplexPoints.map Y.parameter (schemeComplexPoints.map (gaussianAffineFamilyInclusion Y) x.val)
  rw [← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,gaussianAffineParameter_square]

abbrev gaussianAffinePoint (c : ℂ) : schemeComplexPoints A :=
  affineSchemePointEquiv ℂ[X] (Polynomial.aeval c)

theorem gaussianAffinePoint_mem_open (c : ℂ) (hc : g.eval c ≠ 0) :
    gaussianAffinePoint c ∈ UA g := by
  change schemeComplexPoints.underlying (gaussianAffinePoint c) ∈ PrimeSpectrum.basicOpen g
  change g ∉ RingHom.ker (Polynomial.aeval c).toRingHom
  rw [RingHom.mem_ker]
  change ¬ (Polynomial.aeval c g = 0)
  simpa only [Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id] using hc

variable {X : Over A.left} {P : Polynomial ℚ} {D : Has.Core.ProjectivePresentation X}
  (H : ProjectiveHilbertFamily D P) (c : ℂ)

/-- The relative classifying map is an actual complex point of the
Hilbert parameter variety over the original affine coordinate. -/
def gaussianHilbertClassifyingPoint (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter) :
    schemeComplexPoints (H.parameterOverComplex (S := A)) :=
  Over.homMk a.left (by
    have h : a.left ≫ H.parameter.hom = (gaussianAffinePoint c).left := a.w
    change a.left ≫ (H.parameter.hom ≫ A.hom) = _
    rw [← Category.assoc,h]
    exact (gaussianAffinePoint c).w)

theorem gaussianHilbertClassifyingPoint_parameter
    (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter) :
    schemeComplexPoints.map (H.parameterToBase (S := A)) (gaussianHilbertClassifyingPoint H c a) =
      gaussianAffinePoint c :=
  Over.OverMorphism.ext a.w

/-- The selected curve sheet and the original classifying point lie
in the same reduced Hilbert component over the original good open. -/
theorem exists_gaussianHilbertMultisectionPath
    (connected : IntegralComplexAnalyticOpenPathConnected)
    {d g : ℂ[X]} (hdg : d ∣ g) (hc : d.eval c ≠ 0)
    (G : H.Components) (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G)))
    (D' : CompletedHilbertMultisection (hilbertMultisectionMap H G R (PrimeSpectrum.basicOpen g))
      (hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g)) g)
    (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter)
    (ha : a.left (⊥ : PrimeSpectrum ℂ) ∈ G.val)
    (s : schemeComplexPoints D'.E.toOver)
    (hs : schemeComplexPoints.map D'.parameter s ∈ gaussianPrincipalAnalyticParameter g) :
    ∃ t : schemeComplexPoints (hilbertMultisectionSource H G R (PrimeSpectrum.basicOpen g)),
      schemeComplexPoints.map D'.immersion t = s ∧
      ∃ x y : schemeAnalyticOpen (H.parameterOverComplex (S := A))
          ((H.parameterToBase (S := A)).left ⁻¹ᵁ PrimeSpectrum.basicOpen d),
        x.val = gaussianHilbertClassifyingPoint H c a ∧
        y.val = hilbertMultisectionClassifyingPoint H G R g t ∧ Nonempty (Path x y) := by
  obtain ⟨t,ht⟩ := exists_hilbertMultisectionPoint_of_principal H G R g D' s hs
  let x₀ := gaussianHilbertClassifyingPoint H c a
  let y₀ := hilbertMultisectionClassifyingPoint H G R g t
  let b := H.parameterToBase (S := A)
  let X₀ := schemeAnalyticOpen (H.parameterOverComplex (S := A)) (b.left ⁻¹ᵁ PrimeSpectrum.basicOpen d)
  have hx : x₀ ∈ X₀ := by
    change schemeComplexPoints.map b x₀ ∈ UA d
    rw [gaussianHilbertClassifyingPoint_parameter H c a]
    exact gaussianAffinePoint_mem_open d c hc
  have hy : y₀ ∈ X₀ := by
    change schemeComplexPoints.map b y₀ ∈ UA d
    apply gaussianAffinePoint_mem_open_of_projective_mem d
    have he := hilbertMultisectionClassifyingPoint_parameter H G R g D' t
    change schemeComplexPoints.map j (schemeComplexPoints.map b y₀) = _ at he
    rw [he,ht]
    exact gaussianPrincipalAnalyticParameter_le_of_dvd hdg hs
  have hComponentX : schemeComplexPoints.underlying x₀ ∈ G.val := by
    change a.left schemeComplexPoints.basePoint ∈ G.val
    rwa [show schemeComplexPoints.basePoint = (⊥ : PrimeSpectrum ℂ) from Subsingleton.elim _ _]
  let : IsProper B.hom := OAI.PiExponent.ProjectiveLine.structureMap_isProper ℂ
  let : IsOpenImmersion j.left := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  have hA : LocallyOfFiniteType A.hom := j.w ▸ inferInstanceAs (LocallyOfFiniteType (j.left ≫ B.hom))
  exact ⟨t,ht,⟨x₀,hx⟩,⟨y₀,hy⟩,rfl,rfl,
    H.exists_path_between_classifying_points connected hA G (PrimeSpectrum.basicOpen d) ⟨x₀,hx⟩ ⟨y₀,hy⟩
      hComponentX (hilbertMultisectionClassifyingPoint_mem H G R g t)⟩

/-- Smoothness over the literal projective principal open gives
smoothness over the same affine scheme used in the Hilbert construction. -/
theorem gaussianAffineParameter_smoothRestrict
    (hSmooth : Smooth (Y.parameter.left ∣_ (gaussianPrincipalParameterOpen g).opensRange)) :
    Smooth ((gaussianAffineParameter Y).left ∣_ PrimeSpectrum.basicOpen g) := by
  let F := gaussianAffineParameter Y
  let U : A.left.Opens := PrimeSpectrum.basicOpen g
  let k := hilbertCoverBaseInclusion U
  have hk : k.left.opensRange = (gaussianPrincipalParameterOpen g).opensRange :=
    hilbertCoverBaseInclusion_principalRange g
  let b := F.left ∣_ U
  let v := (F.left ⁻¹ᵁ U).ι ≫ (gaussianAffineFamilyInclusion Y).left
  have h₀ : IsPullback F.left (gaussianAffineFamilyInclusion Y).left j.left Y.parameter.left :=
    (IsPullback.of_hasPullback Y.parameter.left j.left).flip
  have h₁ : IsPullback b v k.left Y.parameter.left :=
    (isPullback_morphismRestrict F.left U).paste_vert h₀
  let iso : Arrow.mk b ≅ Arrow.mk (pullback.snd Y.parameter.left k.left) :=
    Arrow.isoMk h₁.flip.isoPullback (Iso.refl _) (by
      change h₁.flip.isoPullback.hom ≫ pullback.snd Y.parameter.left k.left = b ≫ 𝟙 _
      rw [Category.comp_id,h₁.flip.isoPullback_hom_snd])
  exact (MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
    (morphismRestrictOpensRange Y.parameter.left k.left ≪≫ iso.symm)).mp (hk.symm ▸ hSmooth)

#print axioms gaussianAffineBaseOpenHomeomorph_val
#print axioms gaussianAffineTotalOpenHomeomorph_val
#print axioms gaussianAffineParameter_smoothRestrict
#print axioms gaussianAffineOpenParameterMap_compatibility
#print axioms gaussianHilbertClassifyingPoint_parameter
#print axioms exists_gaussianHilbertMultisectionPath

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
