import MumfordUpstream.ProjectiveOddTateTransport

/-! Transport of the primitive signature test along a marked homeomorphism. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open Mumford (rationalOddPart oddRestrictionQuotient)
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev top (W : Variety) := schemePointSpace W.toOver
private abbrev rawPairing (W : Variety) (hW : W.complexDimension = 4) :
    LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])

private theorem mem_openInterior_iff_orthogonal_restriction (W : Variety) (hW : W.complexDimension = 4)
    {U : CS} (u : U ⟶ W.toOver) [IsOpenImmersion u.left] (z : W.rationalCohomology 4) :
    z ∈ openInteriorSubspace W u ↔
      ∀ x, (schemeBettiMap Q 4 u).hom x = 0 → rawPairing W hW x z = 0 := by
  let : FiniteDimensional ℚ (W.rationalCohomology 4) := integralProjective_cohomology_finite W 4
  let r := (schemeBettiMap Q 4 u).hom
  let B := rawPairing W hW
  let E := openInteriorSubspace W u
  obtain ⟨hSym,hND⟩ := projectiveMiddlePairing_symmetric_nondegenerate W hW
  have hK : r.ker = B.orthogonal E := by
    ext x
    rw [LinearMap.mem_ker]
    refine (projectiveOpenInteriorExtension_orthogonal W u hW x).trans ?_
    change (∀ y ∈ E, B x y = 0) ↔ ∀ y ∈ E, B y x = 0
    exact ⟨fun h y hy => (hSym.eq y x).trans (h y hy),
      fun h y hy => (hSym.eq x y).trans (h y hy)⟩
  have hE : E = B.orthogonal r.ker := by
    rw [hK,LinearMap.BilinForm.orthogonal_orthogonal hND hSym.isRefl]
  change z ∈ E ↔ _
  rw [hE]
  rfl

private abbrev cupEquiv {X Y : Variety} (g : top Y ≅ top X) (n : ℕ) :
    X.rationalCohomology n ≃ₗ[ℚ] Y.rationalCohomology n :=
  ((Functor.singularCohomologyFunctor Q n).mapIso g.op).toLinearEquiv

/-- A homeomorphism of pairs identifies the ordinary restriction kernels. -/
theorem markedHomeomorph_restriction_zero_iff {X Y : Variety} {U V : CS}
    (u : U ⟶ X.toOver) (v : V ⟶ Y.toOver)
    (g : top Y ≅ top X) (b : schemePointSpace V ≅ schemePointSpace U)
    (h : b.hom ≫ schemeComplexPointsFunctor.map u = schemeComplexPointsFunctor.map v ≫ g.hom)
    (x : X.rationalCohomology 4) :
    (schemeBettiMap Q 4 u).hom x = 0 ↔ (schemeBettiMap Q 4 v).hom (cupEquiv g 4 x) = 0 := by
  let p := Functor.singularCohomologyPullback Q b.hom 4
  let : IsIso p := ((Functor.singularCohomologyFunctor Q 4).mapIso b.op).isIso_hom
  have he := congrArg (fun t => Functor.singularCohomologyPullback Q t 4) h
  rw [Functor.singularCohomologyPullback_comp,Functor.singularCohomologyPullback_comp] at he
  have hx : p ((schemeBettiMap Q 4 u).hom x) = (schemeBettiMap Q 4 v).hom (cupEquiv g 4 x) :=
    ConcreteCategory.congr_hom he x
  rw [← hx]
  exact (map_eq_zero_iff p.hom (ConcreteCategory.bijective_of_isIso p).injective).symm

/-- The odd Tate theorem is invariant under a homeomorphism preserving
the rational ample class, the marked restriction kernel, and the deck
action in degree four. -/
theorem projectiveOddRestrictionTate_of_homeomorph
    (loc : ProjectiveBoundaryLocalizationDegreeFive) (X Y : Variety)
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (hRCX : RationallyConnected X) (hRCY : RationallyConnected Y)
    {U V : CS} (u : U ⟶ X.toOver) (v : V ⟶ Y.toOver)
    [Nonempty U.left] [Nonempty V.left] [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    (d : X.toOver ⟶ X.toOver) (f : Y.toOver ⟶ Y.toOver)
    (hd : d ≫ d = 𝟙 X.toOver) (hf : f ≫ f = 𝟙 Y.toOver)
    (g : top Y ≅ top X)
    (hAmple : cupEquiv g 2 (fubiniStudyClassQ X) = fubiniStudyClassQ Y)
    (hKer : ∀ x, (schemeBettiMap Q 4 u).hom x = 0 ↔ (schemeBettiMap Q 4 v).hom (cupEquiv g 4 x) = 0)
    (hDeck : ∀ x, cupEquiv g 4 ((schemeBettiMap Q 4 d).hom x) =
      (schemeBettiMap Q 4 f).hom (cupEquiv g 4 x))
    (hTate : (Y.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 f).hom
      (schemeBettiMap Q 4 v).hom) = ⊤) :
    (X.rationalHodgeClasses 2).map (oddRestrictionQuotient (schemeBettiMap Q 4 d).hom
      (schemeBettiMap Q 4 u).hom) = ⊤ := by
  let e := cupEquiv g 4
  let l := (cupEquiv g 6).toLinearMap
  have hPair (a b : X.rationalCohomology 4) :
      normalizedFourfoldMiddlePairing Y hY (e a) (e b) = normalizedFourfoldMiddlePairing X hX a b :=
    normalizedFourfoldMiddlePairing_pullback hX hY g.hom hAmple a b
  have hNonzero : (fubiniStudyTopDegreeQ Y 3 hY.symm)⁻¹ ≠ 0 :=
    inv_ne_zero ((fubiniStudyTopFunctional_eq_positive_normalized Y 3 hY.symm).1)
  have hE (z : openInteriorSubspace X u) : e z.val ∈ openInteriorSubspace Y v := by
    apply (mem_openInterior_iff_orthogonal_restriction Y hY v _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx := (hKer x).mpr hy
    have hz := (mem_openInterior_iff_orthogonal_restriction X hX u z.val).mp z.property x hx
    have he := hPair x z.val
    change (fubiniStudyTopDegreeQ Y 3 hY.symm)⁻¹ * rawPairing Y hY (e x) (e z.val) =
      (fubiniStudyTopDegreeQ X 3 hX.symm)⁻¹ * rawPairing X hX x z.val at he
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hNonzero
  let m := (e.toLinearMap.comp (openInteriorSubspace X u).subtype).codRestrict (openInteriorSubspace Y v) hE
  apply projectiveOddRestrictionTate_transfer_of_normalized loc X Y hX hY hRCX hRCY u v d f hd hf e l m ?_ ?_ hPair hTate
  · ext z
    change e (rationalOddPart (schemeBettiMap Q 4 d).hom (z : X.rationalCohomology 4)) =
      rationalOddPart (schemeBettiMap Q 4 f).hom (e z.val)
    simp only [rationalOddPart,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul,map_sub,hDeck,e]
  · ext x
    symm
    change Functor.singularCohomologyPullback Q g.hom 6
      (singularCohomologyCup (top X) 2 4 (fubiniStudyClassQ X) x) =
      singularCohomologyCup (top Y) 2 4 (fubiniStudyClassQ Y) (e x)
    exact (singularCohomologyCup_pullback g.hom 2 4 (fubiniStudyClassQ X) x).trans
      (congrArg (fun a => singularCohomologyCup (top Y) 2 4 a (e x)) hAmple)

#print axioms projectiveOddRestrictionTate_of_homeomorph
#print axioms markedHomeomorph_restriction_zero_iff

end
end Mumford.Betti
