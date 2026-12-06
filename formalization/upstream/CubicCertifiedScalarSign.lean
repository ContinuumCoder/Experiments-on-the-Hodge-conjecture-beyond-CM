import MumfordUpstream.CubicCertifiedScalarMarkedOpen
import MumfordUpstream.CubicCertifiedStrictInvolution
import MumfordUpstream.CubicRegularProjectiveResolution
import MumfordUpstream.ScalarFibreInvolution

/-! The strict family involution induces the regular cubic deck map
under the marked open of every scalar fibre. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicFormsModel CubicWitnessFiniteAffineAmbient

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

local notation "R" => CertifiedFrameRing
private abbrev C := framedCoefficients.map frameToCertified
private abbrev A (q : CertifiedCubicPlaneParameter) := coefficients q.val.rows q.val.2
private abbrev e (q : CertifiedCubicPlaneParameter) := certifiedFrameEvalAlg q
private abbrev p (q : CertifiedCubicPlaneParameter) := Spec.map (CommRingCat.ofHom (e q).toRingHom)

private theorem cubicAmbientSign_overBase : cubicAmbientSign ≫ cubicAmbientToComplex = cubicAmbientToComplex := by
  rw [cubicAmbient_structure_eq]
  exact cubicAmbientSignOver.w

private theorem scalarRelativeAmbientSign (q : CertifiedCubicPlaneParameter) :
    cubicAmbientSign ≫ cubicComplexAmbientFibre (e q) =
      cubicComplexAmbientFibre (e q) ≫ cubicRelativeAmbientSign R := by
  let a := cubicComplexAmbientFibre (e q)
  let f := pullback.fst cubicAmbientToComplex (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  let g := cubicRelativeAmbientProjection R
  let c := cubicRelativeAmbientSign R
  have ha : a ≫ f = 𝟙 _ := pullback.lift_fst _ _ _
  have ha' : a ≫ g = cubicAmbientToComplex ≫ p q := pullback.lift_snd _ _ _
  have hc : c ≫ f = f ≫ cubicAmbientSign := cubicRelativeAmbientSign_fst R
  have hc' : c ≫ g = g := cubicRelativeAmbientSign_over R
  apply pullback.hom_ext
  · change (cubicAmbientSign ≫ a) ≫ f = (a ≫ c) ≫ f
    rw [Category.assoc,ha,Category.comp_id,Category.assoc,hc,← Category.assoc a,ha,Category.id_comp]
  · change (cubicAmbientSign ≫ a) ≫ g = (a ≫ c) ≫ g
    rw [Category.assoc,ha',← Category.assoc,cubicAmbientSign_overBase,Category.assoc,hc',ha']

variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (Z : RelativeClosedCubic C)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev P := strictTransformScheme (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev j := strictTransformInclusion (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev μ := j D hD Z ≫ (M D hD).toBase
private abbrev f := relativeCubicStrictStructure certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z
private abbrev V := relativeCubicStrictRegularOpen certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z

local instance : IsNoetherianRing R := by
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

/-- The scalar fibre deck map agrees with the given deck map on the
regular open used by the native intersection cohomology. -/
theorem certifiedScalarStrict_markedOpen_equivariant
    (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) = range (movingSectionAmbientPoint q.val.rows q.val.2))
    (s : P D hD Z ⟶ P D hD Z) (hs : s ≫ f D hD Z = f D hD Z)
    (hSign : s ≫ j D hD Z = j D hD Z ≫ (certifiedModificationInvolution D hD).global)
    (u : movingCubicRegularOver q.val hJ ⟶ Over.mk (pullback.snd (f D hD Z) (p q)))
    [IsOpenImmersion u.left]
    (hU : u.left.opensRange = pullback.fst (f D hD Z) (p q) ⁻¹ᵁ V D hD Z)
    (hMap : u.left ≫ pullback.fst (f D hD Z) (p q) ≫ μ D hD Z =
      (movingCubicRegularInclusion q.val hJ).left ≫ cubicDivisorToAmbient (A q) ≫ cubicComplexAmbientFibre (e q)) :
    u ≫ scalarFibreInvolutionOver (f D hD Z) (p q) s hs =
      movingCubicRegularAlgebraicSign q.val hJ ≫ u := by
  let W := pullback (f D hD Z) (p q)
  let a : W ⟶ P D hD Z := pullback.fst _ _
  let b := scalarFibreInvolution (f D hD Z) (p q) s hs
  let r := movingCubicRegularAlgebraicSign q.val hJ
  let t := movingCubicRegularInclusion q.val hJ
  let c := cubicRelativeAmbientSign R
  let L := certifiedModificationInvolution D hD
  let : IsClosedImmersion Z.inclusion := Z.closed
  let m := M D hD
  let : IsProper m.toBase := certifiedRelativeCorrectedModification_proper D hD
  let : IsLocallyNoetherian (cubicRelativeAmbient R) :=
    LocallyOfFiniteType.isLocallyNoetherian (cubicRelativeAmbientProjection R)
  let : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  let w := pullback.fst m.toBase Z.inclusion
  let : IsClosedImmersion w := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase Z.inclusion))
  let : IsLocallyNoetherian (pullback m.toBase Z.inclusion) := LocallyOfFiniteType.isLocallyNoetherian w
  let : QuasiCompact (strictTransformParameter m.toBase Z.inclusion m.outside) := inferInstanceAs
    (QuasiCompact ((strictTransformOffOpen m.toBase Z.inclusion m.outside).ι ≫ w))
  have hμ : s ≫ μ D hD Z = μ D hD Z ≫ c := by
    unfold μ
    rw [← Category.assoc s,hSign,Category.assoc,L.global_over]
    rfl
  have hRu (x : (movingCubicRegularOver q.val hJ).left) : a (u.left x) ∈ V D hD Z := by
    change u.left x ∈ a ⁻¹ᵁ V D hD Z
    rw [← hU]
    exact ⟨x,rfl⟩
  have hSV {x : P D hD Z} (hx : x ∈ V D hD Z) : s x ∈ V D hD Z := by
    change μ D hD Z (s x) ∈ (M D hD).outside
    have he : μ D hD Z (s x) = c (μ D hD Z x) := congrArg (fun g => g x) hμ
    rw [he]
    exact L.outside _ hx
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (u.left ≫ b) ≫ a = (r.left ≫ u.left) ≫ a
    rw [Category.assoc,scalarFibreInvolution_fst,← Category.assoc,Category.assoc r.left]
    apply strictTransform_markedOpen_cancel (M D hD) Z.inclusion
    · rintro y ⟨x,rfl⟩
      exact hSV (hRu x)
    · rintro y ⟨x,rfl⟩
      exact hRu (r.left x)
    · change (u.left ≫ a ≫ s) ≫ μ D hD Z = (r.left ≫ u.left ≫ a) ≫ μ D hD Z
      have hr := congrArg Over.Hom.left (movingCubicRegularAlgebraicSign_comp q.val hJ)
      change r.left ≫ t.left = t.left ≫ cubicDivisorSign (A q) at hr
      let a₀ := cubicDivisorToAmbient (A q)
      let b₀ := cubicComplexAmbientFibre (e q)
      have hI : cubicDivisorSign (A q) ≫ a₀ = a₀ ≫ cubicAmbientSign := cubicDivisorSign_inclusion _
      have hB : cubicAmbientSign ≫ b₀ = b₀ ≫ c := scalarRelativeAmbientSign q
      have hU : u.left ≫ a ≫ μ D hD Z = t.left ≫ a₀ ≫ b₀ := hMap
      calc
        _ = u.left ≫ a ≫ (s ≫ μ D hD Z) := by simp only [Category.assoc]
        _ = (u.left ≫ a ≫ μ D hD Z) ≫ c := by rw [hμ]; simp only [Category.assoc]
        _ = (t.left ≫ a₀ ≫ b₀) ≫ c := congrArg (· ≫ c) hU
        _ = t.left ≫ a₀ ≫ (cubicAmbientSign ≫ b₀) := by rw [hB]; simp only [Category.assoc]
        _ = t.left ≫ ((cubicDivisorSign (A q) ≫ a₀) ≫ b₀) := by rw [hI]; simp only [Category.assoc]
        _ = (r.left ≫ t.left) ≫ a₀ ≫ b₀ := by rw [hr]; simp only [Category.assoc]
        _ = r.left ≫ (t.left ≫ a₀ ≫ b₀) := Category.assoc _ _ _
        _ = _ := by rw [← hU]; simp only [Category.assoc]
  · change (u.left ≫ b) ≫ pullback.snd _ _ = (r.left ≫ u.left) ≫ pullback.snd _ _
    have huOver : u.left ≫ pullback.snd (f D hD Z) (p q) = (movingCubicRegularOver q.val hJ).hom := u.w
    rw [Category.assoc,scalarFibreInvolution_snd,Category.assoc r.left,huOver]
    exact r.w.symm

#print axioms certifiedScalarStrict_markedOpen_equivariant

end
end MumfordUpstream.CubicAmbientTopology
