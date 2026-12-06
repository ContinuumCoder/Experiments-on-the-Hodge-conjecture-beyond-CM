import MumfordUpstream.CubicNativeOddTateHomeomorph
import MumfordUpstream.MarkedOpenHomeomorph
import MumfordUpstream.StratifiedProductMarkedTransport
import MumfordUpstream.ProjectiveBoundaryLocalizationProof
import Mathlib.Topology.LocallyConstant.Basic

/-! Tate type is locally constant in an actual compact marked family with
the two specified cohomological comparisons. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Filter Set Topology TopologicalSpace
open Mumford.Betti Mumford.FiberBettiStalk Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (projectiveBoundaryLocalizationDegreeFive_proved)
open MumfordUpstream.StratifiedProductFiber
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev pull {X Y : TopCat.{0}} (j : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q j n
private abbrev cohom (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev top (W : Variety) := schemePointSpace W.toOver
private def nativeFibreInclusion {X S : TopCat.{0}} (f : X ⟶ S) (s : S) :
    TopCat.of (fiberSpace f s) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

/-- Existence of a projective resolution whose regular locus, deck
map and polarization are those of the literal topological fibre. -/
def NativeCubicMarkedFibre {X S : TopCat.{0}} (f : X ⟶ S) (R : Set X)
    (d : X ⟶ X) (hd : ∀ x, f (d x) = f x)
    (a : cohom X 2) (s : S) (q : CubicPlaneParameter) : Prop :=
  ∃ (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
      range (movingSectionAmbientPoint q.rows q.2))
    (Y : Variety) (u : movingCubicRegularOver q hJ ⟶ Y.toOver)
    (σ : Y.toOver ⟶ Y.toOver) (e : top Y ≅ TopCat.of (fiberSpace f s)),
    Y.complexDimension = 4 ∧ RationallyConnected Y ∧ IsOpenImmersion u.left ∧
      Nonempty (movingCubicRegularOver q hJ).left ∧ IsIntegral (movingCubicRegularOver q hJ).left ∧
      σ ≫ σ = 𝟙 _ ∧ u ≫ σ = movingCubicRegularAlgebraicSign q hJ ≫ u ∧
      (∀ x : top Y, x ∈ range (schemeComplexPointsFunctor.map u) ↔ (e.hom x).val ∈ R) ∧
      schemeComplexPointsFunctor.map σ ≫ e.hom = e.hom ≫ fibreAction d hd s ∧
      pull e.hom 2 (pull (nativeFibreInclusion f s) 2 a) = fubiniStudyClassQ Y

variable {X S : TopCat.{0}} {f : X ⟶ S} {R : Set X} {d : X ⟶ X}
  {hd : ∀ x, f (d x) = f x} {a : cohom X 2} {B : Opens S} {q : B → CubicPlaneParameter}

/-- A path in one marked product chart gives equality of the Tate
properties for its two actual scalar models. -/
theorem nativeCubicOddTate_iff_of_markedFamilyPath
    (F : ∀ s : B, NativeCubicMarkedFibre f R d hd a s.val (q s))
    {s : S} {V : Opens S} (C : StratifiedProductChart f R s V)
    (hV : V ≤ B)
    {t₀ t₁ : V} (p : Path t₀ t₁) :
    CubicNativeOddTate (q ⟨t₀.val,hV t₀.property⟩) ↔
      CubicNativeOddTate (q ⟨t₁.val,hV t₁.property⟩) := by
  let s₀ : B := ⟨t₀.val,hV t₀.property⟩
  let s₁ : B := ⟨t₁.val,hV t₁.property⟩
  obtain ⟨JN,N,u,σ,eN,hN,rN,ou,nu,iu,sN,su,mN,dN,aN⟩ := F s₀
  obtain ⟨JM,M,v,τ,eM,hM,rM,ov,nv,iv,sM,sv,mM,dM,aM⟩ := F s₁
  let e := fibreTransportIso C t₀ t₁
  let g := eN ≪≫ e ≪≫ eM.symm
  let N₀ := schemeComplexPointsFunctor.map u
  let M₀ := schemeComplexPointsFunctor.map v
  let : IsOpenImmersion u.left := ou
  let : IsOpenImmersion v.left := ov
  let : Nonempty (movingCubicRegularOver (q s₀) JN).left := nu
  let : Nonempty (movingCubicRegularOver (q s₁) JM).left := nv
  let : IsIntegral (movingCubicRegularOver (q s₀) JN).left := iu
  let : IsIntegral (movingCubicRegularOver (q s₁) JM).left := iv
  have hg : g.hom ≫ eM.hom = eN.hom ≫ e.hom := by
    simp only [g,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hR (x : top N) : g.hom x ∈ range M₀ ↔ x ∈ range N₀ := by
    rw [mM,mN]
    have h := ConcreteCategory.congr_hom hg x
    change eM.hom (g.hom x) = e.hom (eN.hom x) at h
    rw [h]
    exact fibreTransportIso_regular C t₀ t₁ _
  let hu := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u).isEmbedding
  let hv := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion v).isEmbedding
  let gR := markedOpenHomeomorph M₀ N₀ hv hu g hR
  have hPolar : pull g.hom 2 (fubiniStudyClassQ M) = fubiniStudyClassQ N := by
    rw [← aM,← aN,← ConcreteCategory.comp_apply,
      ← Functor.singularCohomologyPullback_comp,hg,Functor.singularCohomologyPullback_comp,
      ConcreteCategory.comp_apply]
    exact congrArg (pull eN.hom 2) (fibreTransportIso_restrict C p 2 a)
  have hDeck (x : cohom (top M) 4) :
      pull g.hom 4 (schemeBettiMap Q 4 τ x) = schemeBettiMap Q 4 σ (pull g.hom 4 x) := by
    let I := (Functor.singularCohomologyFunctor Q 4).mapIso eM.op
    obtain ⟨y,rfl⟩ := I.toLinearEquiv.surjective x
    let z := fibreAction d hd t₁.val
    let w := fibreAction d hd t₀.val
    let m := schemeComplexPointsFunctor.map τ
    let n := schemeComplexPointsFunctor.map σ
    have h₀ : g.hom ≫ m ≫ eM.hom = eN.hom ≫ e.hom ≫ z := by
      rw [dM,← Category.assoc,hg,Category.assoc]
    have h₁ : n ≫ g.hom ≫ eM.hom = eN.hom ≫ w ≫ e.hom := by
      rw [hg,← Category.assoc,dN,Category.assoc]
    change pull g.hom 4 (pull m 4 (pull eM.hom 4 y)) =
      pull n 4 (pull g.hom 4 (pull eM.hom 4 y))
    have hD := congrArg (pull eN.hom 4) (fibreTransportIso_deck C d hd p 4 y)
    simpa only [Functor.singularCohomologyPullback_comp,ConcreteCategory.comp_apply] using
      (show pull (g.hom ≫ m ≫ eM.hom) 4 y = pull (n ≫ g.hom ≫ eM.hom) 4 y by
        rw [h₀,h₁]
        simpa only [Functor.singularCohomologyPullback_comp,ConcreteCategory.comp_apply] using hD)
  exact (cubicNativeOddTate_iff_of_markedHomeomorph (q s₁) (q s₀) JM JN
    M N hM hN rM rN v u τ σ sM sN sv su g gR
    (markedOpenHomeomorph_comp M₀ N₀ hv hu g hR) hPolar hDeck projectiveBoundaryLocalizationDegreeFive_proved).symm

theorem isLocallyConstant_nativeCubicOddTate_of_markedFamily
    (F : ∀ s : B, NativeCubicMarkedFibre f R d hd a s.val (q s))
    (h : ∀ s : B, ∃ (V : Opens S) (hs : s.val ∈ V) (_ : V ≤ B),
        ∃ (_ : StratifiedProductChart f R s.val V),
      ∀ t : V, Nonempty (Path (⟨s.val,hs⟩ : V) t)) :
    IsLocallyConstant (fun s => CubicNativeOddTate (q s)) := by
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun s => by
    obtain ⟨V,hs,hV,C,hPath⟩ := h s
    filter_upwards [(V.isOpen.preimage continuous_subtype_val).mem_nhds hs] with t ht
    obtain ⟨p⟩ := hPath ⟨t.val,ht⟩
    exact propext (nativeCubicOddTate_iff_of_markedFamilyPath F C hV p).symm

#print axioms nativeCubicOddTate_iff_of_markedFamilyPath
#print axioms isLocallyConstant_nativeCubicOddTate_of_markedFamily

end
end MumfordUpstream.CubicAmbientTopology
