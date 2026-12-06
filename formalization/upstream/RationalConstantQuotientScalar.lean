import MumfordUpstream.RationalOrientationSheaf
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
import OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant

/-! Endomorphisms of the pushed-forward rational constant line are scalar
if its source is connected and the restriction of constants is epic. -/

namespace MumfordUpstream.RationalConstantQuotientScalar

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.SupportCoefficientNormalization
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev P (X : TopCat.{0}) := (Functor.const (Opens X)ᵒᵖ).obj Q
private abbrev L (X : TopCat.{0}) := coefficientLocallyConstantSheaf Q X
private abbrev adj (X : TopCat.{0}) :=
  constantSheafAdj (J X) C (isTerminalTop : IsTerminal (⊤ : Opens X))

local instance (X : TopCat.{0}) : HasSheafify (J X) C := by
  let : PreservesFilteredColimitsOfSize.{0,0} (forget C) := preservesFilteredColimitsOfSize_of_univLE.{0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private def constants (X : TopCat.{0}) : P X ⟶ (L X).presheaf where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ (X := U.unop) ℚ)
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply LocallyConstant.ext
    intro x
    rfl

private instance constantsLocallyInjective (X : TopCat.{0}) :
    Presheaf.IsLocallyInjective (J X) (constants X) where
  equalizerSieve_mem {U} a b hab := by
    intro x hx
    have heq : a = b := congrArg (fun f : LocallyConstant U.unop ℚ => f ⟨x,hx⟩) hab
    exact ⟨U.unop,𝟙 _,heq,hx⟩

private instance constantsLocallySurjective (X : TopCat.{0}) :
    Presheaf.IsLocallySurjective (J X) (constants X) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff (constants X)).2
  intro U f x hx
  let g : LocallyConstant U ℚ := f
  obtain ⟨V,hVU,hxV,hV⟩ := locallyConstant_exists_constant_neighborhood U g ⟨x,hx⟩
  refine ⟨V,hVU,⟨g ⟨x,hx⟩,?_⟩,hxV⟩
  apply LocallyConstant.ext
  exact fun y => (hV y).symm

private def constantToLocallyConstantIso (X : TopCat.{0}) :
    constantRationalSheaf X ≅ L X :=
  let f := (presheafToSheaf (J X) C).map (constants X)
  let hf : IsIso f := ((J X).W_iff (constants X)).mp ((J X).W_of_isLocallyBijective (constants X))
  (@asIso _ _ _ _ f hf) ≪≫ (sheafificationIso (L X)).symm

private theorem constantToLocallyConstantIso_fac (X : TopCat.{0}) :
    toSheafify (J X) (P X) ≫ (constantToLocallyConstantIso X).hom.hom = constants X := by
  change toSheafify (J X) _ ≫ (sheafifyMap (J X) (constants X) ≫
    (isoSheafify (J X) (L X).property).inv) = _
  rw [← Category.assoc,← toSheafify_naturality,Category.assoc,
    ← isoSheafify_hom (J X) (L X).property,
    Iso.hom_inv_id,Category.comp_id]

private def topUnit (X : TopCat.{0}) :
    Q ⟶ (constantRationalSheaf X).presheaf.obj (op ⊤) :=
  (toSheafify (J X) (P X)).app (op ⊤)

private theorem topUnit_isIso (X : TopCat.{0}) [ConnectedSpace X] : IsIso (topUnit X) := by
  let e := (constantToLocallyConstantIso X).hom.hom.app (op ⊤)
  have he : topUnit X ≫ e = (constants X).app (op ⊤) :=
    congrArg (fun a => a.app (op (⊤ : Opens X))) (constantToLocallyConstantIso_fac X)
  letI : IsIso e := inferInstanceAs (IsIso
    ((TopCat.Sheaf.forget C X ⋙ (evaluation (Opens X)ᵒᵖ C).obj (op ⊤)).map (constantToLocallyConstantIso X).hom))
  have hc : IsIso ((constants X).app (op ⊤)) := by
    let h := (TopCat.homeoOfIso (Opens.inclusionTopIso X)).symm
    have hu : Set.range h = Set.univ := Set.range_eq_univ.mpr h.surjective
    letI : PreconnectedSpace (⊤ : Opens X) :=
      ⟨hu ▸ isPreconnected_range h.continuous⟩
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let x : (⊤ : Opens X) := ⟨Classical.choice (inferInstance : Nonempty X),by trivial⟩
    constructor
    · intro a b h
      exact congrArg (fun f : LocallyConstant (⊤ : Opens X) ℚ => f x) h
    · intro f
      let f₀ : LocallyConstant (⊤ : Opens X) ℚ := f
      refine ⟨f₀ x,?_⟩
      exact (LocallyConstant.eq_const f₀ x).symm
  letI : IsIso (topUnit X ≫ e) := he ▸ hc
  exact IsIso.of_isIso_comp_right (topUnit X) e

private abbrev A {S W : TopCat.{0}} (i : S ⟶ W) := (rationalSheafPushforward i).obj (constantRationalSheaf S)
private abbrev unit {S W : TopCat.{0}} (i : S ⟶ W) := constantSheafRestriction i

/-- Every sheaf morphism of this rank-one object is a multiple of its
identity. Only the source of the closed pushforward must be connected. -/
theorem rationalPushforwardConstant_endomorphism_scalar {S W : TopCat.{0}} [ConnectedSpace S]
    (i : S ⟶ W) [Epi (unit i)] (f : A i ⟶ A i) :
    ∃ r : ℚ, f = r • 𝟙 (A i) := by
  let E := (adj W).homEquiv Q (A i)
  let U := topUnit S
  let : IsIso U := topUnit_isIso S
  let g : Q ⟶ _ := E (unit i ≫ f)
  let r : ℚ := inv U (g 1)
  refine ⟨r,(cancel_epi (unit i)).mp ?_⟩
  apply E.injective
  have he : E (unit i) = U := by
    change ((adj W).homEquiv Q (A i) (constantSheafRestriction i)) = U
    rw [Adjunction.homEquiv_unit]
    exact congrArg (fun a => a.app (op (⊤ : Opens W))) (rationalConstantRestriction_unit i)
  have hs : E (unit i ≫ (r • 𝟙 (A i))) = r • U := by
    rw [(adj W).homEquiv_naturality_right,he]
    rfl
  rw [hs]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change g 1 = r • U 1
  have h' : U r = g 1 := Iso.inv_hom_id_apply (asIso U) (g 1)
  have hr : U r = r • U 1 := by
    change U.hom r = r • U.hom 1
    conv_lhs => rw [← mul_one r]
    exact U.hom.map_smul r 1
  exact h'.symm.trans hr

#print axioms rationalPushforwardConstant_endomorphism_scalar

end
end MumfordUpstream.RationalConstantQuotientScalar
