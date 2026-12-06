import MumfordUpstream.PrincipalCartierResidueSignedChart
import MumfordUpstream.AnalyticClosedCartierFormReadout
import MumfordUpstream.AnalyticClosedResidueSignedSections
import MumfordUpstream.AnalyticCartierLogCochain
import MumfordUpstream.SheafHomLocalEquality

/-! The signed analytic Cartier residue is a cochain map to ordinary
closed holomorphic forms with the shifted differential. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.SheafStalkwiseSubcomplex
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
set_option maxRecDepth 13000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] sectionAlgebra

variable {Y V : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  [IsIntegral V.left] [Smooth V.hom] (j : V ⟶ Y) [IsOpenImmersion j.left]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i rfl
local instance principalGlobalIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance principalGlobalSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
private abbrev T (Z : Over complexBase) : TopCat.{0} := schemeComplexPointsFunctor.obj Z
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z
private abbrev G := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)
private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev c := i.ker.subschemeι

variable (hI : Inv i.ker) (hT : Inv (i.ker * ⊤)) (hD : Inv ((⊤ : Y.left.IdealSheafData).comap i))
  (hE : Inv (⊤ : Y.left.IdealSheafData))
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := ⊤))))
  (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y ⊤ i.ker => U.U.1)))
  (hDis : ∀ x, c i x ∉ j.left.opensRange)

private abbrev A (q : ℕ) := analyticCartierLogAdditiveTerm (c i) hI q
private abbrev m := analyticCartierLogOrdinaryTermMap j (c i) hI hDis
private abbrev stalk (x : T Y) := TopCat.Sheaf.forget AddCommGrpCat.{0} (T Y) ⋙
  TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x
private abbrev K := analyticClosedHolomorphicCochains (f i)

def principalCartierOrdinaryResidue (q : ℕ) : A i hI (q+1) ⟶ (K i).X q :=
  G.map (principalAnalyticCartierResidue i hI hT hD hE hB hA q) ≫
    (analyticPushedOrdinaryFormForgetIso i q).hom

theorem principalCartierOrdinaryResidue_eq_of_module (q : ℕ)
    {r : A i hI (q+1) ⟶ (K i).X q}
    {m : (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).obj (cartierLogModule Y (c i) (q+1) hI) ⟶
      (ModulePushforwardSquare.analyticHolomorphicModulePushforward (f i)).obj
        (AnalytifiedForm.analyticHolomorphicFormModuleSheaf (X i) q)}
    (hr : r = G.map m ≫ (analyticPushedOrdinaryFormForgetIso i q).hom)
    (hm : m = principalAnalyticCartierResidue i hI hT hD hE hB hA q) :
    r = principalCartierOrdinaryResidue i hI hT hD hE hB hA q := by
  rw [hr,hm]
  rfl

variable [∀ q, Mono (m j i hI hDis q)]
  (hd : ∀ (q : ℕ) (x : T Y) (a : (stalk x).obj (A i hI q)),
    ∃ b : (stalk x).obj (A i hI (q+1)),
      (stalk x).map (m j i hI hDis (q+1)) b =
        (stalk x).map (m j i hI hDis q ≫ (analyticOpenHolomorphicCochains j).d q (q+1)) a)

private abbrev L := analyticCartierLogCochain j (c i) hI hDis hd
private abbrev ρ := principalCartierOrdinaryResidue i hI hT hD hE hB hA
private abbrev r (W : Opens (T Y)) (q : ℕ)
    (a : (A i hI (q+1)).presheaf.obj (op W)) :=
  (principalAnalyticCartierResidue i hI hT hD hE hB hA q).val.app (op W) a

private theorem readout (W : Opens (T Y)) (q : ℕ) (a : (A i hI (q+1)).presheaf.obj (op W)) :
    (ρ i hI hT hD hE hB hA q).hom.app (op W) a =
      (analyticClosedHolomorphicSections (f i) W q).hom (r i hI hT hD hE hB hA W q a) :=
  analyticPushedOrdinaryFormForgetIso_apply i W q _

private theorem onSection (W : Opens (T Y)) (q : ℕ)
    (h : ∀ a : (A i hI (q+1)).presheaf.obj (op W),
      r i hI hT hD hE hB hA W (q+1) (((L j i hI hDis hd).d (q+1) (q+2)).hom.app (op W) a) =
      -DeRhamComplex.differential (E (X i)) (preimageOpen (f i) W) q
        (r i hI hT hD hE hB hA W q a)) :
    ((L j i hI hDis hd).d (q+1) (q+2) ≫ ρ i hI hT hD hE hB hA (q+1)).hom.app (op W) =
    (ρ i hI hT hD hE hB hA q ≫ (-(K i).d q (q+1))).hom.app (op W) :=
  analyticClosedResidueSigned_section (f i) W (L j i hI hDis hd) (ρ i hI hT hD hE hB hA)
    (r i hI hT hD hE hB hA W) q (readout i hI hT hD hE hB hA W) h

private abbrev U₀ (Y : Over complexBase) [Smooth Y.hom] {D : Scheme.{0}} (i : D ⟶ Y.left)
    [IsClosedImmersion i] := CartierCrossingSectionChart Y i ⊤
private abbrev R (U : U₀ Y i) := Γ(Y.left,U.U.1)

def PrincipalResidueChartCover : Prop :=
  ∀ x : T Y, x ∉ Set.range (schemeComplexPoints.map j) →
    ∃ (U : U₀ Y i) (p : schemeComplexPoints (affineComplexScheme (R i U))),
      schemeComplexPoints.map U.ambientOpenMap p = x ∧ U.c.t = 1 ∧
        IsDomain (R i U) ∧ Algebra.Smooth ℂ (R i U) ∧
        IsDomain (hypersurfaceRing U.c.g) ∧ Algebra.Smooth ℂ (hypersurfaceRing U.c.g)

theorem principalCartierOrdinaryResidue_signed
    (hRange : Set.range j.left = (Set.range (c i))ᶜ)
    (hOff : Set.range (schemeComplexPoints.map j) ⊆ (Set.range (schemeComplexPoints.map (f i)))ᶜ)
    (hCover : PrincipalResidueChartCover j i) (q : ℕ) :
    (L j i hI hDis hd).d (q+1) (q+2) ≫ ρ i hI hT hD hE hB hA (q+1) =
      ρ i hI hT hD hE hB hA q ≫ (-(K i).d q (q+1)) := by
  let L₀ := L j i hI hDis hd
  let r₀ := ρ i hI hT hD hE hB hA
  apply sheafModuleMap_ext_localSections
  intro O x hx
  by_cases hx' : x ∈ Set.range (schemeComplexPoints.map j)
  · let W := O ⊓ ⟨Set.range (schemeComplexPoints.map j),
      (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isOpen_range⟩
    let : IsEmpty (preimageOpen (f i) W) :=
      ⟨fun z => hOff z.property.2 ⟨z.val,rfl⟩⟩
    exact ⟨W,⟨hx,hx'⟩,inf_le_left,analyticClosedResidueSigned_section_of_empty (f i) W L₀ r₀ q⟩
  · obtain ⟨U,p,hp,ht,hDA,hSA,hDQ,hSQ⟩ := hCover x hx'
    let A := R i U
    let g := U.c.g
    let : IsDomain A := hDA
    let : Algebra.Smooth ℂ A := hSA
    let : IsDomain (hypersurfaceRing g) := hDQ
    let : Algebra.Smooth ℂ (hypersurfaceRing g) := hSQ
    let Z := affineComplexScheme A
    let Z₀ := affineComplexScheme (hypersurfaceRing g)
    let : IsIntegral Z.left := inferInstanceAs (IsIntegral (Spec (CommRingCat.of A)))
    let : Smooth Z.hom := inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ A).hom)
    let : IsIntegral Z₀.left := inferInstanceAs (IsIntegral (Spec (CommRingCat.of (hypersurfaceRing g))))
    let : Smooth Z₀.hom := inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).hom)
    let f₀ := U.ambientOpenMap
    let O' := preimageOpen f₀ O
    have hp' : p ∈ O' := show schemeComplexPoints.map f₀ p ∈ O from hp.symm ▸ hx
    obtain ⟨d,Q,hpQ,hQO,hEQ,hCQ,hQ,hQ',hdim⟩ := exists_affinePrincipalNormalChart_in A g U.c.frame
      U.c.normalIndex U.c.normalDerivative O' p hp'
    let B := principalAmbientChartOpen A Q
    let W := (openImageFunctor f₀).obj B
    have hW : W ≤ O := by
      rintro y ⟨z,hz,rfl⟩
      exact hQO hz
    refine ⟨W,⟨p,hpQ,hp⟩,hW,onSection j i hI hT hD hE hB hA hDis hd W q ?_⟩
    intro a
    let b := (L₀.d (q+1) (q+2)).hom.app (op W) a
    let μ := analyticCartierLogCochainInclusion j (c i) hI hDis hd
    have hb : (m j i hI hDis (q+2)).hom.app (op W) b =
        ((analyticOpenHolomorphicCochains j).d (q+1) (q+2)).hom.app (op W)
          ((m j i hI hDis (q+1)).hom.app (op W) a) :=
      ConcreteCategory.congr_hom (congrArg (fun z => z.hom.app (op W)) (μ.comm (q+1) (q+2)).symm) a
    exact principalCartierResidue_signedOnChart j i hI hT hD hE hB hA hDis hRange
      U ht Q hEQ hCQ hQ hQ' hdim q a b hb

#print axioms principalCartierOrdinaryResidue_signed

theorem principalCartierOrdinaryResidue_signed_of_eq
    (hRange : Set.range j.left = (Set.range (c i))ᶜ)
    (hOff : Set.range (schemeComplexPoints.map j) ⊆ (Set.range (schemeComplexPoints.map (f i)))ᶜ)
    (hCover : PrincipalResidueChartCover j i)
    (r : ∀ q : ℕ, (L j i hI hDis hd).X (q+1) ⟶ (K i).X q)
    (hr : ∀ q, r q = ρ i hI hT hD hE hB hA q) :
    ∀ q, (L j i hI hDis hd).d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-(K i).d q (q+1)) := by
  intro q
  rw [hr, hr]
  exact principalCartierOrdinaryResidue_signed j i hI hT hD hE hB hA hDis hd hRange hOff hCover q

#print axioms principalCartierOrdinaryResidue_signed_of_eq

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
