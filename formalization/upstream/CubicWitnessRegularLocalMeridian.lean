import MumfordUpstream.CubicWitnessRegularAnalyticLog
import MumfordUpstream.CubicWitnessRegularComplementHomeomorphism
import MumfordUpstream.CubicWitnessRegularConnected
import MumfordUpstream.CubicWitnessRegularLocalizationFirstSquare
import MumfordUpstream.AffineNativeCartierMeridianBetti
import MumfordUpstream.AffineAnalyticLogSectionEvaluation
import MumfordUpstream.AnalyticComplementChartFormReadout
import MumfordUpstream.AnalyticCartierInjectiveLocalClass

/-! The actual regular cubic admits a logarithmic meridian section
whose class survives in the derived direct image on the complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex KaehlerDifferential
open Mumford.Cubic
open MumfordUpstream.AffineNativeForms MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.AnalyticOpenComplementChart
open MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicAlgebraicAmbient
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev W := CubicAlgebraicAmbient.witnessOriginalComplementOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev c := i.ker.subschemeι
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev T₀ := schemeComplexPointsFunctor.obj W
private abbrev A₀ := AddCommGrpCat.{0}
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint

open CubicAlgebraicAmbient in
local instance meridianAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance meridianRegularNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance meridianRegularIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance meridianOriginalDivisorSmooth : Smooth (i ≫ Y.hom) :=
  (Over.w witnessRegularDivisorInclusion).symm ▸ (inferInstance : Smooth D.hom)
local instance meridianNativeChartScalar (V : Y.left.Opens) : Algebra ℂ Γ(Y.left,V) :=
  specSectionScalarAlgebra Y.hom V
local instance meridianComplementMetric : MetrizableSpace T₀ := by
  let : MetrizableSpace CubicAmbientTopology.CompactAmbient := compactAmbient_metrizableSpace
  exact witnessOriginalComplementHomeomorph.symm.isEmbedding.metrizableSpace
local instance meridianComplementContractible : StronglyLocallyContractibleSpace T₀ :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace
    (RegularSmoothness.NativeModel W) (schemeComplexPoints W)

private abbrev L := witnessRegularAnalyticLogCochain
private abbrev O := analyticOpenHolomorphicCochains j
private abbrev inc := witnessRegularAnalyticLogInclusion
private abbrev m := analyticCartierLogOrdinaryTermMap j c hI hJ
local instance meridianCartierMono : ∀ n, Mono (m n) := witnessRegularAnalyticLogOrdinary_mono

private theorem exists_regularMeridianCenter : ∃ x : T,
    x ∉ Set.range (schemeComplexPoints.map j) := by
  letI : PathConnectedSpace CubicRegularAmbient.cubicRegularTop := cubicRegularTop_pathConnected
  let y : CubicRegularAmbient.cubicRegularTop := Classical.choice inferInstance
  let x : (schemeComplexPointsFunctor.obj D) :=
    witnessOriginalRegularPointHomeomorph y
  refine ⟨schemeComplexPoints.map witnessRegularDivisorInclusion x,?_⟩
  rw [witnessOriginalComplementInRegular_range]
  exact fun hx => hx ⟨x,rfl⟩

/-- Degree one of the logarithmic comparison is nonzero on the actual
original regular cubic pair. -/
theorem witnessRegularLogInjective_homology_nonzero :
    homologyMap (analyticLogToComplementInjectiveCochain j c hI hJ
      witnessRegularAnalyticLogDifferential) 1 ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_regularMeridianCenter
  obtain ⟨U,k,z,hz,hxU,hNormal⟩ := exists_witnessRegularLocalNormalChart x hx
  let A := Γ(Y.left,U.U.1)
  let g := U.t
  obtain ⟨hDA,hSA,hDQ,hSQ⟩ := affineRegularCartierChart_ringGeometry i U.U z hz g U.principal
  let : IsDomain A := hDA
  let : Algebra.Smooth ℂ A := hSA
  let : IsDomain (hypersurfaceRing g) := hDQ
  let : Algebra.Smooth ℂ (hypersurfaceRing g) := hSQ
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis U.frame
  let Z := affineComplexScheme A
  let : IsIntegral Z.left := inferInstanceAs (IsIntegral (Spec A))
  let : Smooth Z.hom := inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ A).hom)
  let : IsIntegral (affineOver A).left := inferInstanceAs (IsIntegral (Spec A))
  let : Smooth (affineOver A).hom := inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ A).hom)
  let f : Z ⟶ Y := overAffineFromSpec Y U.U.2
  let j' := affinePrincipalComplementInclusion A g
  let i' := affineDivisorSchemeInclusion A g
  let hI' := affineDivisorSchemeInclusion_invertible A g U.regular
  let hJ' := affinePrincipalComplement_divisor_disjoint A g
  obtain ⟨hWI,hWS⟩ := affinePrincipalComplement_smoothIntegral A g U.regular
  let : IsIntegral (affinePrincipalComplementOver A g).left := hWI
  let : Smooth (affinePrincipalComplementOver A g).hom := hWS
  have hEq : c.ker.ideal U.U = Ideal.span {g} := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact U.principal
  let hComp := witnessRegularCartier_complementRange
  let u := affineCartierComplementLift c j U.U g hEq hComp
  let : IsOpenImmersion u.left := affineCartierComplementLift_isOpenImmersion c j U.U g hEq hComp
  let H := affineCartierComplementLift_comp c j U.U g hEq hComp
  let HR := affineCartierComplement_preimage c j U.U g hEq hComp
  let F := openImageFunctor f
  let P := Opens.map (schemeComplexPointsFunctor.map f)
  have hxR : x.underlying ∈ Set.range f.left := by
    change x.underlying ∈ Set.range U.U.2.fromSpec
    rwa [U.U.2.range_fromSpec]
  obtain ⟨p,hp⟩ := (mem_analyticOpenRange_iff f x).mpr hxR
  have hp₀ : schemeComplexPoints.map f p = x := hp
  have hp' : p ∉ Set.range (schemeComplexPoints.map j') := by
    rintro ⟨v,hv⟩
    apply hx
    refine ⟨schemeComplexPoints.map u v,?_⟩
    have hh := ConcreteCategory.congr_hom (congrArg schemeComplexPointsFunctor.map H) v
    rw [Functor.map_comp,Functor.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at hh
    exact hh.trans ((congrArg (schemeComplexPoints.map f) hv).trans hp₀)
  have hpD : ∃ p₀ : schemeComplexPoints (affineOver (hypersurfaceRing g)),
      schemeComplexPoints.map (affinePrincipalDivisorMap A g) p₀ = p := by
    apply (affinePrincipalDivisorPoint_mem_range_iff A g p).mpr
    exact not_ne_iff.mp (fun hn => hp' ((affinePrincipalComplement_point_mem_range_iff A g p).mpr hn))
  let d := affineLogNumeratorSection A 1 g U.regular (nativeLogMeridian g)
  let a (B : Opens (schemeComplexPoints Z)) := analyticCartierOpenChartSectionEquiv f c i' hI hI' 1
    (cartierPrincipalOpenSectionIso U hI 1) B
  let b (B : Opens (schemeComplexPoints Z)) := analyticUnitSectionOn Z B d
  let hB (B : Opens (schemeComplexPoints Z)) (n : ℕ) :=
    analyticComplementChartOrdinarySectionMap j j' f u H B n
  let s := analyticCartierLogOrdinaryTermMap j' i' hI' hJ'
  have hSquare (B : Opens (schemeComplexPoints Z)) (v : (L.X 1).presheaf.obj (op (F.obj B))) :
      hB B 1 ((m 1).hom.app (op (F.obj B)) v) = (s 1).hom.app (op B) (a B v) :=
    analyticComplementChartOrdinarySectionMap_cartier_comm j j' f u H c i' hI hI' hJ hJ' 1
      (cartierPrincipalOpenSectionIso U hI 1) (cartierPrincipalOpenSectionIso_comp_regular U hI 1) B v
  obtain ⟨d₀,Q,hpQ,hQtop,hEQ,hCQ,hQ,hQ',hd₀⟩ :=
    exists_affinePrincipalNormalChart_in A g U.frame k hNormal ⊤ p (by trivial)
  let B₀ : Opens (schemeComplexPoints Z) := ⟨Q.source,Q.open_source⟩
  let V₀ := F.obj B₀
  have hxV₀ : x ∈ V₀ := ⟨p,hpQ,hp₀⟩
  let v₀ : (L.X 1).presheaf.obj (op V₀) := (a B₀).symm (b B₀)
  have hv₀ : a B₀ v₀ = b B₀ := (a B₀).apply_symm_apply _
  obtain ⟨z₀,hz₀,hzB₀⟩ := affinePrincipalCartierMeridian_betti_nonzero A g U.regular Q hQ hQ' hEQ
    (by obtain ⟨p₀,hp₀⟩ := hpD; exact ⟨p₀,hp₀ ▸ hpQ⟩)
  let J := analyticOpenHolomorphicCochains j'
  let read₀ := SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel (affinePrincipalComplementOver A g))
    (schemeComplexPoints (affinePrincipalComplementOver A g)) (preimageOpen j' B₀)
  have hv₁ : hB B₀ 1 ((m 1).hom.app (op V₀) v₀) = (read₀ 1).hom z₀.val := by
    rw [hSquare,hv₀,analyticCartierLogOrdinaryTermMap_apply]
    exact congrArg (read₀ 1).hom hz₀.symm
  have hvC : (O.d 1 2).hom.app (op V₀) ((m 1).hom.app (op V₀) v₀) = 0 := by
    apply (analyticComplementChartOrdinarySectionMap_injective j j' f u H HR B₀ 2)
    rw [analyticComplementChartOrdinarySectionMap_d]
    change (J.d 1 2).hom.app (op B₀) (hB B₀ 1 ((m 1).hom.app (op V₀) v₀)) = hB B₀ 2 0
    rw [hv₁,analyticOpenHolomorphicCochains_d_apply]
    have hz := (Representatives.mem_cochainCocycles_iff _ 1 z₀.val).mp z₀.property
    change DeRhamComplex.differential (RegularSmoothness.NativeModel (affinePrincipalComplementOver A g))
      (preimageOpen j' B₀) 1 z₀.val = 0 at hz
    rw [hz,map_zero]
    unfold hB analyticComplementChartOrdinarySectionMap
    rw [map_zero,map_zero]
  have hvD : (L.d 1 2).hom.app (op V₀) v₀ = 0 := by
    let F₀ := TopCat.Sheaf.forget A₀ T
    let F₁ := (evaluation (Opens T)ᵒᵖ A₀).obj (op V₀)
    let E₀ := F₀ ⋙ F₁
    let : F₀.IsRightAdjoint := (sheafificationAdjunction (Opens.grothendieckTopology T) A₀).isRightAdjoint
    let : PreservesFiniteLimits F₁ := inferInstanceAs
      (PreservesFiniteLimits ((evaluation (Opens T)ᵒᵖ A₀).obj (op V₀)))
    let : PreservesFiniteLimits E₀ := inferInstanceAs (PreservesFiniteLimits (F₀ ⋙ F₁))
    let : Mono (E₀.map (m 2)) := Functor.map_mono E₀ (m 2)
    apply (AddCommGrpCat.mono_iff_injective (E₀.map (m 2))).mp inferInstance
    rw [map_zero]
    have hn := ConcreteCategory.congr_hom (congrArg (fun v => v.hom.app (op V₀)) (inc.comm 1 2)) v₀
    change (O.d 1 2).hom.app (op V₀) ((m 1).hom.app (op V₀) v₀) =
      (m 2).hom.app (op V₀) ((L.d 1 2).hom.app (op V₀) v₀) at hn
    exact hn.symm.trans hvC
  apply analyticCartierInjectiveLocalClass_nonzero j c hI hJ witnessRegularAnalyticLogDifferential
    x V₀ hxV₀ v₀ hvD
  intro V hxV t
  let V' := P.obj V
  have hpV' : p ∈ V' := by
    change schemeComplexPoints.map f p ∈ V
    rw [hp₀]
    exact hxV
  obtain ⟨d₁,Q',hpQ',hQ'V,hEQ',hCQ',hQ₁,hQ₂,hd₁⟩ :=
    exists_affinePrincipalNormalChart_in A g U.frame k hNormal V' p hpV'
  let B₁ : Opens (schemeComplexPoints Z) := ⟨Q'.source,Q'.open_source⟩
  let V₁ := F.obj B₁
  have h₁ : V₁ ≤ V := by
    rintro y ⟨a,ha,rfl⟩
    exact hQ'V ha
  let t₁ := homOfLE h₁
  have h₂ : B₁ ≤ B₀ := by
    have h := (P.map (t₁ ≫ t)).le
    rw [preimage_openImage f B₁,preimage_openImage f B₀] at h
    exact h
  let e := homOfLE h₂
  let v : (L.X 1).presheaf.obj (op V₁) := (L.X 1).presheaf.map (t₁ ≫ t).op v₀
  have hv : a B₁ v = b B₁ := by
    have he : t₁ ≫ t = F.map e := Subsingleton.elim _ _
    change a B₁ ((L.X 1).presheaf.map (t₁ ≫ t).op v₀) = b B₁
    rw [he]
    have h := analyticCartierOpenChartSectionEquiv_restrict f c i' hI hI' 1
      (cartierPrincipalOpenSectionIso U hI 1) e v₀
    let ℓ := ((StructureMorphism.algebraicModuleHolomorphicAnalytification Z).obj
      (cartierLogModule Z i' 1 hI')).val.map e.op
    change a B₁ ((L.X 1).presheaf.map (F.map e).op v₀) =
      ℓ (a B₀ v₀) at h
    rw [h,hv₀]
    exact analyticUnitSectionOn_res A 0 g U.regular e d
  obtain ⟨z₁,hz₁,hzB₁⟩ := affinePrincipalCartierMeridian_betti_nonzero A g U.regular Q' hQ₁ hQ₂ hEQ'
    (by obtain ⟨p₀,hp₀⟩ := hpD; exact ⟨p₀,hp₀ ▸ hpQ'⟩)
  let w := (m 1).hom.app (op V₁) v
  have hw : (O.d 1 2).hom.app (op V₁) w = 0 := by
    have hn := ConcreteCategory.congr_hom
      (congrArg (fun v => v.hom.app (op V₁)) (inc.comm 1 2)) v
    have hnat := ConcreteCategory.congr_hom ((L.d 1 2).hom.naturality (t₁ ≫ t).op) v₀
    change (L.d 1 2).hom.app (op V₁) v =
      (L.X 2).presheaf.map (t₁ ≫ t).op ((L.d 1 2).hom.app (op V₀) v₀) at hnat
    rw [hvD,map_zero] at hnat
    change (O.d 1 2).hom.app (op V₁) w =
      (m 2).hom.app (op V₁) ((L.d 1 2).hom.app (op V₁) v) at hn
    rw [hn,hnat,map_zero]
  have hwB : hB B₁ 1 w =
      (SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel (affinePrincipalComplementOver A g))
        (schemeComplexPoints (affinePrincipalComplementOver A g)) (preimageOpen j' B₁) 1).hom z₁.val := by
    rw [hSquare,hv,analyticCartierLogOrdinaryTermMap_apply]
    exact congrArg _ hz₁.symm
  obtain ⟨ζ,hζ,hBetti⟩ := analyticComplementChartOrdinarySectionMap_detectsPeriod j j' f u H B₁ w hw z₁ hwB hzB₁
  exact ⟨V₁,t₁,ζ,hζ,hBetti⟩

#print axioms witnessRegularLogInjective_homology_nonzero

local instance meridianRegularDerived : HasDerivedCategory (T.Sheaf A₀) := HasDerivedCategory.standard _

/-- The first cohomology of the logarithmic comparison on the fixed regular
pair detects the ordinary meridian of its actual cubic divisor. -/
theorem witnessRegularLogLocalizationMap_homology_nonzero :
    (DerivedCategory.Plus.homologyFunctor (T.Sheaf A₀) 1).map witnessRegularLogLocalizationMap ≠ 0 :=
  witnessRegularLogLocalizationMap_nonzero_of_standard 1
    (analyticLogToStandardComplement_homology_nonzero j c hI hJ witnessRegularAnalyticLogDifferential 1
      witnessRegularLogInjective_homology_nonzero)

#print axioms witnessRegularLogLocalizationMap_homology_nonzero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
