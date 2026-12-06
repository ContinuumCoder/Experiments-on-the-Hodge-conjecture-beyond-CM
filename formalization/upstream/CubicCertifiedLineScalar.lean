import MumfordUpstream.CubicCertifiedScalarModel
import MumfordUpstream.RelativeScalarFibreBaseChange
import MumfordUpstream.PrincipalLineScalarPoints
import MumfordUpstream.CubicNativeTateMarkedFamily
import MumfordUpstream.CubicMarkedTangentRationalConnection
import MumfordUpstream.CertifiedStrictLineReady
import MumfordUpstream.CubicCertifiedMarkedProjectiveModel
import MumfordUpstream.CubicBranchTangentLine

/-! The genuine scalar compact model supplies the marked fibre of the
same proper family used for isotopy. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace MvPolynomial
open Mumford.Betti Mumford.FiberBettiStalk Mumford.Cubic Mumford.Cubic.Toric
open Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open CubicWitnessFiniteAffineAmbient CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicCompactAffineChart
open CubicAlgebraicFormsModel MumfordUpstream.RelativeBoundaryCoordinates MumfordUpstream.StratifiedProductFiber
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti.SchemeProductTopology
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
set_option maxRecDepth 12000

local notation "R" => CertifiedFrameRing
private abbrev C := framedCoefficients.map frameToCertified
private abbrev A (q : CertifiedCubicPlaneParameter) := coefficients q.val.rows q.val.2
private abbrev η (q : CertifiedCubicPlaneParameter) := Spec.map (CommRingCat.ofHom (certifiedFrameEval q))
private abbrev b := (affineSchemeOver ℂ R).hom
private abbrev Q := ModuleCat.of ℚ ℚ

local instance : IsNoetherianRing R := by
  letI : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

variable (Z : RelativeClosedCubic C) (D : Fin 2 → Fin 4 → BranchPolynomial R)
  (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev X := strictTransformScheme (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev j := strictTransformInclusion (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev f := relativeCubicStrictStructure certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z
private abbrev U := relativeCubicStrictRegularOpen certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z

variable (d : Polynomial ℂ) (α : R →ₐ[ℂ] Localization.Away d)
private abbrev B := affineSchemeOver ℂ (Localization.Away d)
private abbrev g := Spec.map (CommRingCat.ofHom α.toRingHom)
private abbrev W := relativeLineFamily d (f Z D hD) α
private abbrev π := relativeLineFamilyProjection d (f Z D hD) α
private abbrev p (s : principalLineWindow d) := (principalLineScalarPoint d s).left
private abbrev P := principalLinePointMap d (π Z D hD d α)
private abbrev V := markedOpenPoints (X := W Z D hD d α)
  (pullback.fst (f Z D hD) (g d α) ⁻¹ᵁ U Z D hD)
private abbrev αOver : g d α ≫ b = (B d).hom := (affineAlgHomOverSpecEquiv ℂ _ _ α).w

theorem certifiedLineScalarSpecialization (s : principalLineWindow d) (q : CertifiedCubicPlaneParameter)
    (hα : (polynomialOpenEvalComplex d s.val s.property).comp α = certifiedFrameEvalAlg q) :
    p d s ≫ g d α = η q := by
  change (principalLineScalarPoint d s).left ≫ Spec.map (CommRingCat.ofHom α.toRingHom) = _
  rw [principalLineScalarPoint_left,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun e : R →+* ℂ => Spec.map (CommRingCat.ofHom e)) (congrArg AlgHom.toRingHom hα)

variable (δ : X Z D hD ⟶ X Z D hD) (hδ : δ ≫ f Z D hD = f Z D hD)

abbrev certifiedLineSign := relativeBaseChangeInvolution (f Z D hD) (g d α) (B d).hom δ hδ

theorem certifiedLineSign_projection :
    certifiedLineSign Z D hD d α δ hδ ≫ π Z D hD d α = π Z D hD d α :=
  Over.OverMorphism.ext (scalarFibreInvolution_snd (f Z D hD) (g d α) δ hδ)

theorem certifiedLineSign_preserves_parameter (x : schemeComplexPoints (W Z D hD d α)) :
    P Z D hD d α (schemeComplexPointsFunctor.map (certifiedLineSign Z D hD d α δ hδ) x) =
      P Z D hD d α x := by
  have h := congrArg (fun h => schemeComplexPoints.map h x) (certifiedLineSign_projection Z D hD d α δ hδ)
  rw [schemeComplexPoints.map_comp] at h
  exact congrArg (fun y => (gaussianPrincipalParameterHomeomorph d y).val) h

variable (n : ℕ) (i : X Z D hD ⟶ pullback (projectiveSpaceToBase n) b)
  [IsClosedImmersion i] (hi : i ≫ pullback.snd _ _ = f Z D hD)

def certifiedLineAmpleClass :
    Basic.singularCohomology Q (schemePointSpace (W Z D hD d α)) 2 :=
  schemeBettiMap Q 2 (relativeBaseChangeTotalMorphism (f Z D hD) (g d α) b (B d).hom (αOver d α))
    (relativeProjectiveTotalAmpleClass (f Z D hD) b n i hi)

private theorem lineMarkedScalarData (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    (hSign : δ ≫ j Z D hD = j Z D hD ≫ (certifiedModificationInvolution D hD).global)
    (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) = range (movingSectionAmbientPoint q.val.rows q.val.2))
    [IsIntegral (cubicDivisorScheme (A q))]
    (p₀ : complexBase ⟶ Spec (.of R)) (hp₀ : p₀ = η q) :
    ∃ (_ : IsIntegral (pullback (f Z D hD) p₀))
      (u : movingCubicRegularOver q.val hJ ⟶ Over.mk (pullback.snd (f Z D hD) p₀)),
      ∃ hu : IsOpenImmersion u.left, letI := hu
      u.left.opensRange = pullback.fst (f Z D hD) p₀ ⁻¹ᵁ U Z D hD ∧
      u ≫ scalarFibreInvolutionOver (f Z D hD) p₀ δ hδ =
        movingCubicRegularAlgebraicSign q.val hJ ≫ u := by
  subst p₀
  obtain ⟨hI,u,hu,hU,hMu⟩ := exists_certifiedScalarStrict_integralMarked Z D hD hCharts q hJ
  let : IsOpenImmersion u.left := hu
  exact ⟨hI,u,hu,hU,certifiedScalarStrict_markedOpen_equivariant D hD Z q hJ δ hδ hSign u hU hMu⟩

/-- The scalar comparison retains the original cubic open, the deck
action and the restriction of one ample class from the total space. -/
theorem exists_certifiedLineNativeMarkedFibre
    [T2Space (schemeComplexPoints (W Z D hD d α))]
    (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    (hδ₂ : δ ≫ δ = 𝟙 _)
    (hSign : δ ≫ j Z D hD = j Z D hD ≫ (certifiedModificationInvolution D hD).global)
    (s : principalLineWindow d) (q : CertifiedCubicPlaneParameter)
    (hα : (polynomialOpenEvalComplex d s.val s.property).comp α = certifiedFrameEvalAlg q)
    (hJ : cubicProjectiveJacobianLocus (A q) = range (movingSectionAmbientPoint q.val.rows q.val.2))
    [IsIntegral (cubicDivisorScheme (A q))]
    (hn : (A q).a6.f ≠ 0)
    (χ : CubicCompactAffineChart.CompactAffineRingAt (A q) false →ₐ[ℂ] ℂ)
    (hχ : χ (finiteTangentOpenEquation (A q)) ≠ 0) :
    NativeCubicMarkedFibre (P Z D hD d α) (V Z D hD d α)
      (schemeComplexPointsFunctor.map (certifiedLineSign Z D hD d α δ hδ))
      (certifiedLineSign_preserves_parameter Z D hD d α δ hδ)
      (certifiedLineAmpleClass Z D hD d α n i hi) s.val q.val := by
  let p₀ := p d s ≫ g d α
  have hp₀ : p₀ = η q := certifiedLineScalarSpecialization d α s q hα
  let b₀ := (B d).hom
  let hp : p d s ≫ b₀ = 𝟙 _ := (principalLineScalarPoint d s).w
  let hbp : p₀ ≫ b = 𝟙 _ := (Category.assoc _ _ _).trans
    ((congrArg (p d s ≫ ·) (αOver d α)).trans hp)
  have hSmooth : Smooth (pullback.snd (f Z D hD) p₀) := hp₀.symm ▸
    certifiedScalarStrict_smooth Z D hD hCharts q hJ.le
  obtain ⟨hInt,u,hu,hU,hSu⟩ :=
    lineMarkedScalarData Z D hD δ hδ hCharts hSign q hJ p₀ hp₀
  let Y := relativeProjectiveScalarVariety (f Z D hD) b p₀ hbp n i hi hSmooth hInt
  let s₀ := scalarFibreInvolutionOver (f Z D hD) p₀ δ hδ
  let k := relativeBaseChangedScalarInclusion (f Z D hD) (g d α) (p d s) b₀ hp
  let m := relativeBaseChangeTotalMorphism (f Z D hD) (g d α) b b₀ (αOver d α)
  let l := relativeProjectiveFibreInclusion (f Z D hD) b p₀ hbp
  let E₀ := relativeIteratedScalarFibreIso (f Z D hD) (g d α) (p d s)
  let hZ : CompactSpace (schemeComplexPoints (Over.mk (pullback.snd (f Z D hD) p₀))) :=
    (relativeProjectiveScalarPresentation (f Z D hD) b p₀ hbp n i hi).compactSpace_complexPoints
  let hY := @Homeomorph.compactSpace _ _ _ _ hZ
    (TopCat.homeoOfIso (schemeComplexPointsFunctor.mapIso E₀.symm))
  let hW : T2Space (schemeComplexPoints (W Z D hD d α)) := inferInstance
  let E₁ := @relativeBaseChangedScalarPointHomeomorph _ _ _
    (f Z D hD) (g d α) (p d s) b₀ hp hY hW
  let E₂ := principalLineScalarFibreHomeomorph d (π Z D hD d α) s
  let E : schemePointSpace Y.toOver ≅ TopCat.of (fiberSpace (P Z D hD d α) s.val) :=
    TopCat.isoOfHomeo (E₁.trans E₂)
  let : IsOpenImmersion u.left := hu
  let : IsIntegral (cubicFamilyAlgebraicOver (A q)).left := inferInstanceAs (IsIntegral (cubicDivisorScheme (A q)))
  let : Nonempty (movingCubicRegularOver q.val hJ).left := movingCubicRegularOver_nonempty q.val hJ
  have hUIntegral : IsIntegral (movingCubicRegularOver q.val hJ).left :=
    isIntegral_of_isOpenImmersion (movingCubicRegularInclusion q.val hJ).left
  have hE (x : schemePointSpace Y.toOver) : (E.hom x).val = schemeComplexPoints.map k x :=
    @relativeBaseChangedScalarPointHomeomorph_val _ _ _
      (f Z D hD) (g d α) (p d s) b₀ hp hY hW x
  have hL : k ≫ m = l := by
    apply Over.OverMorphism.ext
    exact relativeBaseChangedScalarInclusion_fst _ _ _ _ _
  refine ⟨hJ,Y,u,s₀,E,cubicCompactModel_dimension q.val hJ Y u,
    rationallyConnected_of_markedCubicTangentChart q.val hJ hn χ hχ Y u,hu,
    movingCubicRegularOver_nonempty q.val hJ,hUIntegral,
    scalarFibreInvolutionOver_sq _ _ _ _ hδ₂,hSu,?_,?_,?_⟩
  · intro x
    change x ∈ range (schemeComplexPoints.map u) ↔
      (E.hom x).val.underlying ∈ pullback.fst (f Z D hD) (g d α) ⁻¹ᵁ U Z D hD
    rw [schemeComplexPoints.range_map_of_isOpenImmersion,← Scheme.Hom.coe_opensRange,hU,hE]
    change x.underlying ∈ pullback.fst (f Z D hD) p₀ ⁻¹ᵁ U Z D hD ↔
      (schemeComplexPoints.map k x).underlying ∈ pullback.fst (f Z D hD) (g d α) ⁻¹ᵁ U Z D hD
    let z := schemeComplexPoints.underlying x
    have hk := relativeBaseChangedScalarInclusion_fst (f Z D hD) (g d α) (p d s) b₀ hp
    have hz := congrArg (fun e : (Over.mk (pullback.snd (f Z D hD) p₀)).left ⟶ X Z D hD => e z) hk
    change pullback.fst (f Z D hD) p₀ z ∈ U Z D hD ↔
      pullback.fst (f Z D hD) (g d α) (k.left z) ∈ U Z D hD
    exact (congrArg (fun w => w ∈ U Z D hD) hz.symm).to_iff
  · apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    have hK := relativeBaseChangedScalarInclusion_deck (f Z D hD) (g d α) (p d s) b₀ hp δ hδ
    change (E.hom (schemeComplexPoints.map s₀ x)).val =
      schemeComplexPoints.map (certifiedLineSign Z D hD d α δ hδ) (E.hom x).val
    simp only [hE,← schemeComplexPoints.map_comp]
    exact congrArg (fun u => schemeComplexPoints.map u x) hK
  · let F : TopCat.of (fiberSpace (P Z D hD d α) s.val) ⟶ schemePointSpace (W Z D hD d α) :=
      TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
    have hF : E.hom ≫ F = schemeComplexPointsFunctor.map k := by
      ext x
      exact hE x
    change Functor.singularCohomologyPullback Q E.hom 2
      (Functor.singularCohomologyPullback Q F 2 (certifiedLineAmpleClass Z D hD d α n i hi)) = _
    rw [← ConcreteCategory.comp_apply,← Functor.singularCohomologyPullback_comp,hF]
    change (schemeBettiMap Q 2 m ≫ schemeBettiMap Q 2 k) (relativeProjectiveTotalAmpleClass _ _ n i hi) = _
    have hm : schemeBettiMap Q 2 (k ≫ m) =
        schemeBettiMap Q 2 m ≫ schemeBettiMap Q 2 k :=
      (schemeBettiFunctor Q 2).map_comp m.op k.op
    rw [← hm,hL]
    exact relativeProjectiveTotalAmpleClass_restrict (f Z D hD) b n i hi p₀ hbp hSmooth hInt

#print axioms exists_certifiedLineNativeMarkedFibre

include hi hδ in
theorem isLocallyConstant_certifiedLineNativeTate
    (hd : d ≠ 0) (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    (hδ₂ : δ ≫ δ = 𝟙 _)
    (hSign : δ ≫ j Z D hD = j Z D hD ≫ (certifiedModificationInvolution D hD).global)
    (q : principalLineWindow d → CertifiedCubicPlaneParameter)
    (he : ∀ s, (polynomialOpenEvalComplex d s.val s.property).comp α = certifiedFrameEvalAlg (q s))
    (hJ : ∀ s, cubicProjectiveJacobianLocus (A (q s)) =
      range (movingSectionAmbientPoint (q s).val.rows (q s).val.2))
    (hI : ∀ s, IsIntegral (cubicDivisorScheme (A (q s))))
    (hn : ∀ s, (A (q s)).a6.f ≠ 0)
    (hTangent : ∀ s, ∃ χ : CubicCompactAffineChart.CompactAffineRingAt (A (q s)) false →ₐ[ℂ] ℂ,
      χ (finiteTangentOpenEquation (A (q s))) ≠ 0) :
    IsLocallyConstant (fun s => CubicNativeOddTate (q s).val) := by
  let PP := Over.mk (projectiveSpaceToBase n)
  obtain ⟨j₀,hJ₀,_,_⟩ := relativeProjectiveLineEmbedding d (f Z D hD) α n i hi
  let : IsClosedImmersion j₀.left := hJ₀
  let : T2Space (schemeComplexPoints PP) :=
    OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveScheme.projectiveSchemeComplexPoints_t2Space n
  let : T2Space (schemeComplexPoints (B d)) := (gaussianPrincipalParameterHomeomorph d).isEmbedding.t2Space
  let : T2Space (schemeComplexPoints (productScheme PP (B d))) :=
    (productPointsHomeomorph PP (B d)).isEmbedding.t2Space
  let : T2Space (schemeComplexPoints (W Z D hD d α)) :=
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion j₀).isEmbedding.t2Space
  let F (s : principalLineWindow d) :
      NativeCubicMarkedFibre (P Z D hD d α) (V Z D hD d α)
        (schemeComplexPointsFunctor.map (certifiedLineSign Z D hD d α δ hδ))
        (certifiedLineSign_preserves_parameter Z D hD d α δ hδ)
        (certifiedLineAmpleClass Z D hD d α n i hi) s.val (q s).val := by
    let : IsIntegral (cubicDivisorScheme (A (q s))) := hI s
    obtain ⟨χ,hχ⟩ := hTangent s
    exact exists_certifiedLineNativeMarkedFibre Z D hD d α δ hδ n i hi hCharts hδ₂ hSign
      s (q s) (he s) (hJ s) (hn s) χ hχ
  have hfibres (t : ℂ) (ht : d.eval t ≠ 0) :
      IsIntegral (pullback (π Z D hD d α).left
          (Spec.map (CommRingCat.ofHom (polynomialOpenEvalComplex d t ht).toRingHom))) := by
    let s : principalLineWindow d := ⟨t,ht⟩
    rw [← principalLineScalarPoint_left d s]
    let p₀ := p d s ≫ g d α
    let : IsIntegral (cubicDivisorScheme (A (q s))) := hI s
    obtain ⟨hInt,_,_,_,_⟩ := lineMarkedScalarData Z D hD δ hδ hCharts hSign (q s) (hJ s)
      p₀ (certifiedLineScalarSpecialization d α s (q s) (he s))
    let e := (relativeIteratedScalarFibreIso (f Z D hD) (g d α) (p d s)).inv
    exact @IsIntegral.of_isIso _ _ hInt e.left inferInstance
  refine isLocallyConstant_nativeCubicOddTate_of_markedFamily
    (f := P Z D hD d α) (B := principalLineWindow d) (q := fun s => (q s).val) F ?_
  intro s
  obtain ⟨T,hs,hSub,hContract,⟨K⟩⟩ := exists_certifiedStrictLineProduct_of_evaluations
    D hD Z d α hd hCharts (fun t ht => ⟨q ⟨t,ht⟩,he ⟨t,ht⟩,(hJ ⟨t,ht⟩).le⟩)
    hfibres n i hi s.val s.property
  let : ContractibleSpace T := hContract
  refine ⟨T,hs,hSub,K,fun t => ?_⟩
  exact PathConnectedSpace.joined (⟨s.val,hs⟩ : T) t

/-- A certified one-parameter family uses the same corrected modification
and the same projective embedding for all its fibres. -/
theorem isLocallyConstant_certifiedLineNativeTate_of_ring
    (d : Polynomial ℂ) (hd : d ≠ 0) (α : R →ₐ[ℂ] Localization.Away d)
    (q : principalLineWindow d → CertifiedCubicPlaneParameter)
    (he : ∀ s, (polynomialOpenEvalComplex d s.val s.property).comp α = certifiedFrameEvalAlg (q s))
    (hJ : ∀ s, cubicProjectiveJacobianLocus (A (q s)) =
      range (movingSectionAmbientPoint (q s).val.rows (q s).val.2))
    (hI : ∀ s, IsIntegral (cubicDivisorScheme (A (q s))))
    (hn : ∀ s, (A (q s)).a6.f ≠ 0)
    (hTangent : ∀ s, ∃ χ : CompactAffineRingAt (A (q s)) false →ₐ[ℂ] ℂ,
      χ (finiteTangentOpenEquation (A (q s))) ≠ 0) :
    IsLocallyConstant (fun s => CubicNativeOddTate (q s).val) := by
  obtain ⟨Z⟩ := exists_relativeClosedCubic C
  obtain ⟨D,hD,hCharts,n,i,hClosed,hi⟩ := exists_certifiedMarkedProjectiveModel Z
  let : IsClosedImmersion i := hClosed
  obtain ⟨δ,hδ₂,hδ,hSign⟩ := exists_certifiedStrictInvolution D hD C Z
  exact isLocallyConstant_certifiedLineNativeTate Z D hD d α δ hδ n i hi hd hCharts hδ₂ hSign
    q he hJ hI hn hTangent

private theorem locallyConstant_of_lineWindow_eq {d d' : Polynomial ℂ} {p : ℂ → Prop}
    (h : ∀ t, d.eval t ≠ 0 ↔ d'.eval t ≠ 0)
    (hp : IsLocallyConstant (fun t : principalLineWindow d => p t.val)) :
    IsLocallyConstant (fun t : principalLineWindow d' => p t.val) := by
  let E : principalLineWindow d' ≃ₜ principalLineWindow d :=
    Homeomorph.setCongr (Set.ext fun t => (h t).symm)
  exact hp.comp_continuous E.continuous

/-- The Tate condition along the original branch line is locally
constant on its certified parameter window. -/
theorem isLocallyConstant_nativeTate_on_certifiedBranchLine
    (r : CubicBranchParameter) (d₀ : Polynomial ℂ) (h₀ : d₀.eval 0 ≠ 0)
    (hFibre : ∀ t, d₀.eval t ≠ 0 → CertifiedCubicTangentFibre (branchLineFromWitness r t)) :
    IsLocallyConstant (fun t : principalLineWindow d₀ =>
      CubicNativeOddTate (branchLineFromWitness r t.val).toPlaneParameter) := by
  obtain ⟨d,hD₀,α,hα⟩ := exists_certifiedBranchLineRing r d₀ h₀
    (fun t ht => ⟨(hFibre t ht).1,(hFibre t ht).2.1⟩)
  have hd : d ≠ 0 := by
    have h := (hD₀ 0).mpr h₀
    intro hh
    rw [hh,Polynomial.eval_zero] at h
    exact h rfl
  let r' (s : principalLineWindow d) : CertifiedCubicPlaneParameter :=
    ⟨(branchLineFromWitness r s.val).toPlaneParameter,(hFibre s.val ((hD₀ s.val).mp s.property)).2.1⟩
  have hf (s : principalLineWindow d) : CertifiedCubicTangentFibre (branchLineFromWitness r s.val) :=
    hFibre s.val ((hD₀ s.val).mp s.property)
  have hT := isLocallyConstant_certifiedLineNativeTate_of_ring d hd α r'
    (fun s => hα s.val s.property)
    (fun s => (hf s).2.2.1) (fun s => (hf s).2.2.2.1)
    (fun s => (hf s).2.2.2.2.1) (fun s => (hf s).2.2.2.2.2)
  exact locallyConstant_of_lineWindow_eq (p := fun t =>
    CubicNativeOddTate (branchLineFromWitness r t).toPlaneParameter) hD₀ hT

#print axioms isLocallyConstant_nativeTate_on_certifiedBranchLine

end
end MumfordUpstream.CubicAmbientTopology
