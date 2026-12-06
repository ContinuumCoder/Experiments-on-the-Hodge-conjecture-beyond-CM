import MumfordUpstream.BoundaryLocalizationFromNeighborhood
import MumfordUpstream.BettiProductPushforward
import MumfordUpstream.NativeProjectiveProduct
import MumfordUpstream.ProjectiveAnalyticConnected
import MumfordUpstream.GaussianEllipticHodgeRank

/-! Degree-four boundary localization on a projective fourfold follows
from degree five by testing against an elliptic cup pair. -/

namespace Mumford.Coniveau

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set
open Mumford.Betti Mumford.GeometricCorrespondences
open Mumford.ExternalCupKoszul
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1600
set_option maxHeartbeats 4400000

private abbrev mapSecond (C : Variety) {X Y : Variety} (f : X.toOver ⟶ Y.toOver) :
    (nativeProduct C X).toOver ⟶ (nativeProduct C Y).toOver :=
  BinaryFan.IsLimit.lift (nativeProductLimit C Y) (nativeProductFst C X) (nativeProductSnd C X ≫ f)

private theorem mapSecond_fst (C : Variety) {X Y : Variety} (f : X.toOver ⟶ Y.toOver) :
    mapSecond C f ≫ nativeProductFst C Y = nativeProductFst C X :=
  BinaryFan.IsLimit.lift_fst (nativeProductLimit C Y) _ _

private theorem mapSecond_snd (C : Variety) {X Y : Variety} (f : X.toOver ⟶ Y.toOver) :
    mapSecond C f ≫ nativeProductSnd C Y = nativeProductSnd C X ≫ f :=
  BinaryFan.IsLimit.lift_snd (nativeProductLimit C Y) _ _

private theorem projectiveMap_isProper {X Y : Variety} (f : X.toOver ⟶ Y.toOver) : IsProper f.left := by
  have hp : IsProper (f.left ≫ Y.structureMap) := by
    rw [show f.left ≫ Y.structureMap = X.structureMap from f.w]
    exact X.presentation.isProper
  exact @IsProper.of_comp _ _ _ f.left Y.structureMap hp Y.presentation.isProper.toIsSeparated

private theorem pointIso_inv_first (C X : Variety) (z : (nativeProduct C X).analyticSpace) :
    ((nativeProductPointIso C X).inv z).1 = pointsMap (nativeProductFst C X) z := by
  have h := ConcreteCategory.congr_hom (nativeProductPointIso_fst C X)
    ((nativeProductPointIso C X).inv z)
  change pointsMap (nativeProductFst C X) ((nativeProductPointIso C X).hom
    ((nativeProductPointIso C X).inv z)) = _ at h
  rw [(nativeProductPointIso C X).inv_hom_id_apply] at h
  exact h.symm

private theorem pointIso_inv_second (C X : Variety) (z : (nativeProduct C X).analyticSpace) :
    ((nativeProductPointIso C X).inv z).2 = pointsMap (nativeProductSnd C X) z := by
  have h := ConcreteCategory.congr_hom (nativeProductPointIso_snd C X)
    ((nativeProductPointIso C X).inv z)
  change pointsMap (nativeProductSnd C X) ((nativeProductPointIso C X).hom
    ((nativeProductPointIso C X).inv z)) = _ at h
  rw [(nativeProductPointIso C X).inv_hom_id_apply] at h
  exact h.symm

private theorem inverseImage_range_subset_mapSecond_range (C : Variety) {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) :
    (pointsMap (nativeProductSnd C Y)) ⁻¹' range (pointsMap f) ⊆ range (pointsMap (mapSecond C f)) := by
  intro z hz
  obtain ⟨x,hx⟩ := hz
  let c := pointsMap (nativeProductFst C Y) z
  let v := (nativeProductPointIso C X).hom (c,x)
  have hV : (nativeProductPointIso C X).inv v = (c,x) :=
    (nativeProductPointIso C X).hom_inv_id_apply _
  refine ⟨v, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (nativeProductPointIso C Y).inv).injective
  apply Prod.ext
  · rw [pointIso_inv_first,pointIso_inv_first]
    have he := congrArg (fun g => pointsMap g v) (mapSecond_fst C f)
    have hm := ConcreteCategory.congr_hom
      (schemeComplexPointsFunctor.map_comp (mapSecond C f) (nativeProductFst C Y)) v
    have hc := congrArg Prod.fst hV
    rw [pointIso_inv_first] at hc
    exact hm.symm.trans (he.trans hc)
  · rw [pointIso_inv_second,pointIso_inv_second]
    have he := congrArg (fun g => pointsMap g v) (mapSecond_snd C f)
    have hm₁ := ConcreteCategory.congr_hom
      (schemeComplexPointsFunctor.map_comp (mapSecond C f) (nativeProductSnd C Y)) v
    have hm₂ := ConcreteCategory.congr_hom
      (schemeComplexPointsFunctor.map_comp (nativeProductSnd C X) f) v
    have hq := congrArg Prod.snd hV
    rw [pointIso_inv_second] at hq
    exact hm₁.symm.trans (he.trans (hm₂.trans ((congrArg (pointsMap f) hq).trans hx)))

theorem degreeFour_boundary_from_degreeFive
    (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (X : Variety) (hX : X.complexDimension = 4) (k : ℕ)
    (E : Fin k → Variety) (j : ∀ i, (E i).toOver ⟶ X.toOver)
    (hE : ∀ i, (E i).complexDimension = 3) :
    supportedCohomology X (⋃ i, range (pointsMap (j i))) 4 ≤
      ⨆ i, (pushforward (j i) 2 4 4 (by rw [hE i]) (by rw [hX])).range := by
  classical
  let C := MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliaryVariety .E₀
  have hC : C.complexDimension = 1 :=
    MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliary_complexDimension _
  have hrank : Module.finrank ℚ (C.rationalCohomology 1) = 2 :=
    MumfordUpstream.GaussianAuxiliaryCurves.compactEllipticRationalBetti_finrank
  let : Nontrivial (C.rationalCohomology 1) := Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  obtain ⟨α,hα⟩ := exists_ne (0 : C.rationalCohomology 1)
  obtain ⟨β,hβ,_⟩ := exists_pairing_separator C 1 1 (by rw [hC]) ⊥
    (show α ∉ (⊥ : Submodule ℚ (C.rationalCohomology 1)) from
      fun ha => hα ((Submodule.mem_bot ℚ).mp ha))
  let P := nativeProduct C X
  let first := nativeProductFst C X
  let second := nativeProductSnd C X
  let g (i : Fin k) := mapSecond C (j i)
  have hP : 5+5 = 2*P.complexDimension := by dsimp [P]; rw [nativeProduct_dim,hC,hX]
  have hEP (i : Fin k) : 3+5 = 2*(nativeProduct C (E i)).complexDimension := by
    rw [nativeProduct_dim,hC,hE i]
  let G := ⨆ i, (pushforward (j i) 2 4 4 (by rw [hE i]) (by rw [hX])).range
  let L := ⨆ i, (pushforward (g i) 3 5 5 (hEP i) hP).range
  intro a ha
  change a ∈ G
  by_contra h
  obtain ⟨b,hb,hsep⟩ := exists_pairing_separator X 4 4 (by rw [hX]) G h
  have hPull (i : Fin k) : pullback (j i) 4 b = 0 := by
    apply pullback_eq_zero_of_pairing_pushforward_eq_zero (j i) 2 4 4 (by rw [hE i]) (by rw [hX]) b
    intro v
    apply hsep
    exact (le_iSup (fun i => (pushforward (j i) 2 4 4 (by rw [hE i]) (by rw [hX])).range) i)
      ⟨v,rfl⟩
  let a' := externalCup (pointsMap first) (pointsMap second) 1 4 (α ⊗ₜ[ℚ] a)
  let b' := externalCup (pointsMap first) (pointsMap second) 1 4 (β ⊗ₜ[ℚ] b)
  have ha' : a' ∈ L := by
    apply localization P hP k (fun i => nativeProduct C (E i)) g (fun i => projectiveMap_isProper (g i)) hEP
    have hSecond : pullback second 4 a ∈ supportedCohomology P (⋃ i, range (pointsMap (g i))) 4 := by
      apply pullback_mem_supportedCohomology second _ 4 ha
      intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i,inverseImage_range_subset_mapSecond_range C (j i) hi⟩
    dsimp only [a']
    rw [externalCup_tmul]
    exact cup_right_mem_supportedCohomology P 1 4 _ hSecond
  have hPull' (i : Fin k) : pullback (g i) 5 b' = 0 := by
    have h₁ : g i ≫ first = nativeProductFst C (E i) ≫ 𝟙 C.toOver := by
      rw [Category.comp_id]
      exact mapSecond_fst C (j i)
    have h₂ : g i ≫ second = nativeProductSnd C (E i) ≫ j i := mapSecond_snd C (j i)
    change pullback (g i) (1+4)
      (externalCup (pointsMap first) (pointsMap second) 1 4 (β ⊗ₜ[ℚ] b)) = 0
    rw [pullback_externalCup_distributes _ _ _ _ _ _ _ h₁ h₂, hPull, TensorProduct.tmul_zero,map_zero]
  have hZero : pairing P 5 5 hP a' b' = 0 := by
    suffices hL : L ≤ LinearMap.ker ((pairingLinear P 5 5 hP).flip b') from hL ha'
    apply iSup_le
    intro i x hx
    obtain ⟨v,rfl⟩ := hx
    rw [LinearMap.mem_ker]
    change pairing P 5 5 hP (pushforward (g i) 3 5 5 (hEP i) hP v) b' = 0
    rw [pairing_pushforward,hPull']
    exact map_zero (pairingLinear (nativeProduct C (E i)) 3 5 (hEP i) v)
  let : PathConnectedSpace C.analyticSpace := Mumford.integralProjective_analyticPathConnected C
  let : PathConnectedSpace X.analyticSpace := Mumford.integralProjective_analyticPathConnected X
  let : PathConnectedSpace P.analyticSpace := Mumford.integralProjective_analyticPathConnected P
  obtain ⟨κ,hκ,hProduct⟩ := exists_product_pairing_factor first second (nativeProductPointIso C X).hom
    (nativeProductPointIso_fst C X) (nativeProductPointIso_snd C X) (nativeProduct_dim C X)
  have hFormula : pairing P 5 5 hP a' b' =
      (-1 : ℚ)^4 * κ * pairing C 1 1 (by rw [hC]) α β * pairing X 4 4 (by rw [hX]) a b :=
    hProduct 1 4 1 4 (by rw [hC]) (by rw [hX]) α a β b
  rw [hFormula] at hZero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hκ) hβ) hb) hZero

#print axioms degreeFour_boundary_from_degreeFive

end
end Mumford.Coniveau
