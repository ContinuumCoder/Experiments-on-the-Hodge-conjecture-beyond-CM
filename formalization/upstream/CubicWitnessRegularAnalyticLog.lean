import MumfordUpstream.CubicWitnessRegularLogAnalyticGeometry
import MumfordUpstream.AnalyticComplementCartierSections
import MumfordUpstream.AnalyticCartierComplementSections
import MumfordUpstream.AffineNativeCartierLogSections
import MumfordUpstream.SheafChartSectionComparison

/-! Analytification of the Cartier log complex on the original smooth
witness pair, with its differential inherited from the actual complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential
open Mumford.Cubic MumfordUpstream.AffineNativeForms
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.AnalyticOpenComplementChart
open MumfordUpstream.SheafCochainChartGluing
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev I := i.ker
private abbrev c := I.subschemeι
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev C := AddCommGrpCat.{0}

open CubicAlgebraicAmbient in
local instance ambientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral

local instance regularAnalyticLogAmbientNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance regularAnalyticLogAmbientIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance originalDivisorSmooth : Smooth (i ≫ Y.hom) :=
  (Over.w witnessRegularDivisorInclusion).symm ▸ (inferInstance : Smooth D.hom)
local instance originalChartScalar (V : Y.left.Opens) : Algebra ℂ Γ(Y.left,V) :=
  specSectionScalarAlgebra Y.hom V

private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint
private abbrev K := analyticOpenHolomorphicCochains j
private abbrev L := analyticCartierLogAdditiveTerm (Y := Y) c hI
private abbrev m := analyticCartierLogOrdinaryTermMap j c hI hJ

private def LogSectionNeighborhood (W : Opens T) : Prop :=
  (∀ n, Function.Injective ((m n).hom.app (op W))) ∧
  (∀ (n : ℕ) (s : (L n).presheaf.obj (op W)),
    ∃ t : (L (n+1)).presheaf.obj (op W),
      (m (n+1)).hom.app (op W) t = (K.d n (n+1)).hom.app (op W) ((m n).hom.app (op W) s))

private theorem of_bijective {W : Opens T} (h : ∀ n, Function.Bijective ((m n).hom.app (op W))) :
    LogSectionNeighborhood W :=
  ⟨fun n => (h n).1,fun n s => (h (n+1)).2 ((K.d n (n+1)).hom.app (op W) ((m n).hom.app (op W) s))⟩

private theorem on_divisor (O : Opens T) (x : T) (hx : x ∈ O)
    (hxj : x ∉ Set.range (schemeComplexPoints.map j)) :
    ∃ W : Opens T, x ∈ W ∧ W ≤ O ∧ LogSectionNeighborhood W := by
  obtain ⟨U,k,z,hz,hxU,hNormal⟩ := exists_witnessRegularLocalNormalChart x hxj
  let A := Γ(Y.left,U.U.1)
  let t := U.t
  obtain ⟨hDA,hSA,hDQ,hSQ⟩ := affineRegularCartierChart_ringGeometry i U.U z hz t U.principal
  let : IsDomain A := hDA
  let : Algebra.Smooth ℂ A := hSA
  let : IsDomain (hypersurfaceRing t) := hDQ
  let : Algebra.Smooth ℂ (hypersurfaceRing t) := hSQ
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis U.frame
  let Z := affineComplexScheme A
  let : IsIntegral Z.left := inferInstanceAs (IsIntegral (Spec A))
  let : Smooth Z.hom := inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ A).hom)
  let f : Z ⟶ Y := overAffineFromSpec Y U.U.2
  let j' := affinePrincipalComplementInclusion A t
  let i' := affineDivisorSchemeInclusion A t
  let iI' := affineDivisorSchemeInclusion_invertible A t U.regular
  let hJ' := affinePrincipalComplement_divisor_disjoint A t
  obtain ⟨hWI,hWS⟩ := affinePrincipalComplement_smoothIntegral A t U.regular
  let : IsIntegral (affinePrincipalComplementOver A t).left := hWI
  let : Smooth (affinePrincipalComplementOver A t).hom := hWS
  have hEq : c.ker.ideal U.U = Ideal.span {t} := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact U.principal
  let hComp := witnessRegularCartier_complementRange
  let u := affineCartierComplementLift c j U.U t hEq hComp
  let : IsOpenImmersion u.left := affineCartierComplementLift_isOpenImmersion c j U.U t hEq hComp
  let H := affineCartierComplementLift_comp c j U.U t hEq hComp
  let HR := affineCartierComplement_preimage c j U.U t hEq hComp
  have hxR : x.underlying ∈ Set.range f.left := by
    change x.underlying ∈ Set.range U.U.2.fromSpec
    rwa [U.U.2.range_fromSpec]
  obtain ⟨p,hp⟩ := (mem_analyticOpenRange_iff f x).mpr hxR
  let O' := (Opens.map (schemeComplexPointsFunctor.map f)).obj O
  have hp' : p ∈ O' := by
    change schemeComplexPoints.map f p ∈ O
    have hp₀ : schemeComplexPoints.map f p = x := hp
    rw [hp₀]
    exact hx
  obtain ⟨B,hpB,hBO,bi,bd⟩ := exists_affineNativeCartierLogSectionNeighborhood A t U.frame k
    U.regular hNormal O' p hp'
  let W := (openImageFunctor f).obj B
  have hW : W ≤ O := by
    rintro y ⟨a,ha,rfl⟩
    exact hBO ha
  refine ⟨W,⟨p,hpB,hp⟩,hW,?_⟩
  let a := fun n => analyticCartierOpenChartSectionEquiv f c i' hI iI' n
    (cartierPrincipalOpenSectionIso U hI n) B
  let hB := fun n => analyticComplementChartOrdinarySectionMap j j' f u H B n
  let s := analyticCartierLogOrdinaryTermMap j' i' iI' hJ'
  have hSquare (n : ℕ) (v : (L n).presheaf.obj (op W)) :
      hB n ((m n).hom.app (op W) v) = (s n).hom.app (op B) (a n v) :=
    analyticComplementChartOrdinarySectionMap_cartier_comm j j' f u H c i' hI iI' hJ hJ' n
      (cartierPrincipalOpenSectionIso U hI n) (cartierPrincipalOpenSectionIso_comp_regular U hI n) B v
  constructor
  · intro n
    exact sections_injective_of_chartComparison m s W B n (a n) (hB n) (hSquare n) (bi n)
  · intro n v
    refine derivative_mem_image_of_chartComparison m s W B n (a n) (hB n) (hSquare n)
      (a (n+1)) (hB (n+1)) ?_ (hSquare (n+1)) ?_ v (bd n (a n v))
    · exact analyticComplementChartOrdinarySectionMap_injective j j' f u H HR B (n+1)
    · exact analyticComplementChartOrdinarySectionMap_d j j' f u H B n

private theorem section_neighborhood (O : Opens T) (x : T) (hx : x ∈ O) :
    ∃ W : Opens T, x ∈ W ∧ W ≤ O ∧ LogSectionNeighborhood W := by
  by_cases h : x ∈ Set.range (schemeComplexPoints.map j)
  · obtain ⟨W,hxW,hWO,hW⟩ := exists_analyticCartierLogOpen_bijective_offDivisor j c hI hJ O x hx h
    exact ⟨W,hxW,hWO,of_bijective hW⟩
  · exact on_divisor O x hx h

theorem witnessRegularAnalyticLogOrdinary_mono (n : ℕ) : Mono (m n) := by
  apply mono_of_localSections m n
  intro O x hx
  obtain ⟨W,hxW,hWO,hW⟩ := section_neighborhood O x hx
  exact ⟨W,hxW,hWO,hW.1 n⟩

private abbrev stalk (x : T) := TopCat.Sheaf.forget C T ⋙ TopCat.Presheaf.stalkFunctor C x

theorem witnessRegularAnalyticLogDifferential (q : ℕ) (x : T) (a : (stalk x).obj (L q)) :
    ∃ b : (stalk x).obj (L (q+1)), (stalk x).map (m (q+1)) b =
      (stalk x).map (m q ≫ K.d q (q+1)) a := by
  apply d_stalkwise_of_localSections m q ?_ x a
  intro O y hy s
  obtain ⟨W,hyW,hWO,hW⟩ := section_neighborhood O y hy
  let u := (L q).presheaf.map (homOfLE hWO).op s
  obtain ⟨t,ht⟩ := hW.2 q u
  exact ⟨W,hyW,homOfLE hWO,t,ht⟩

local instance witnessRegularAnalyticLogMono : ∀ n, Mono (m n) :=
  witnessRegularAnalyticLogOrdinary_mono

def witnessRegularAnalyticLogCochain : CochainComplex (T.Sheaf C) ℕ :=
  analyticCartierLogCochain j c hI hJ witnessRegularAnalyticLogDifferential

def witnessRegularAnalyticLogInclusion : witnessRegularAnalyticLogCochain ⟶ K :=
  analyticCartierLogCochainInclusion j c hI hJ witnessRegularAnalyticLogDifferential

#print axioms witnessRegularAnalyticLogCochain
#print axioms witnessRegularAnalyticLogInclusion

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
