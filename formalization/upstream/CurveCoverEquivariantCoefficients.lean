import Mathlib.Algebra.Module.Projective
import MumfordUpstream.CurveCoverCompactImage

/-! # Splitting rational coefficient systems descended from a finite cover -/

namespace MumfordUpstream.CurveCoverEquivariantCoefficients

open CategoryTheory Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveSheafLifting
open MumfordUpstream.CurveCoverCompactImage
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

section Descent

variable {U S : TopCat.{0}} (p : U ⟶ S) {G : Type} [Group G]
  (deck : G → U ≃ₜ U) (hdeck : ∀ (g : G) (x : U), p (deck g x) = p x)

private abbrev Sections (M : Coeff) := (rationalSheafPushforward p).obj (coefficientLocallyConstantSheaf M U)

private def deckPreimage {U' S' : TopCat.{0}} {G' : Type}
    (p' : U' ⟶ S') (deck' : G' → U' ≃ₜ U') (hdeck' : ∀ (g : G') (x : U'), p' (deck' g x) = p' x)
    (g : G') (V : Opens S') : C((Opens.map p').obj V, (Opens.map p').obj V) := by
  let W := (Opens.map p').obj V
  have hm (x : W) : deck' g x.val ∈ W := by
    change p' (deck' g x.val) ∈ V
    rw [hdeck' g x.val]
    exact x.property
  exact ⟨fun x => ⟨deck' g x.val, hm x⟩,
    ((deck' g).continuous.comp continuous_subtype_val).subtype_mk _⟩

private def deckOnSections (M : Coeff) (ρ : G →* M ≃ₗ[ℚ] M) (g : G) : Sections p M ⟶ Sections p M where
  hom :=
    { app V := ModuleCat.ofHom
        { toFun a := ⟨fun x => ρ g (a (deckPreimage p deck hdeck g⁻¹ V.unop x)),
            (a.isLocallyConstant.comp_continuous (deckPreimage p deck hdeck g⁻¹ V.unop).continuous).comp _⟩
          map_add' a b := LocallyConstant.ext (fun _ => (ρ g).map_add _ _)
          map_smul' r a := LocallyConstant.ext (fun _ => (ρ g).map_smul _ _) }
      naturality _ _ _ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply LocallyConstant.ext
        intro x
        rfl }

private def descentDefect (M : Coeff) (ρ : G →* M ≃ₗ[ℚ] M) :
    Sections p M ⟶ ∏ᶜ (fun _ : G => Sections p M) :=
  Pi.lift fun g => deckOnSections p deck hdeck M ρ g - 𝟙 _

/-- The descended coefficient sheaf consists of the deck-equivariant
locally constant functions on the preimages of opens. -/
abbrev descendedCoefficients (M : Coeff) (ρ : G →* M ≃ₗ[ℚ] M) : RationalSheaves S :=
  kernel (descentDefect p deck hdeck M ρ)

private def coefficientMap {M N : Coeff} (a : M →ₗ[ℚ] N) : Sections p M ⟶ Sections p N :=
  (rationalSheafPushforward p).map (coefficientLocallyConstantSheafMap M U (ModuleCat.ofHom a))

private theorem coefficientMap_comm {M N : Coeff} (ρ : G →* M ≃ₗ[ℚ] M) (σ : G →* N ≃ₗ[ℚ] N)
    (a : M →ₗ[ℚ] N) (ha : ∀ (g : G) (x : M), a (ρ g x) = σ g (a x)) (g : G) :
    deckOnSections p deck hdeck M ρ g ≫ coefficientMap p a =
      coefficientMap p a ≫ deckOnSections p deck hdeck N σ g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change LocallyConstant ((Opens.map p).obj V.unop) M at x
  apply LocallyConstant.ext
  intro v
  exact ha g (x (deckPreimage p deck hdeck g⁻¹ V.unop v))

private theorem descentDefect_comp {M N : Coeff} (ρ : G →* M ≃ₗ[ℚ] M) (σ : G →* N ≃ₗ[ℚ] N)
    (a : M →ₗ[ℚ] N) (ha : ∀ (g : G) (x : M), a (ρ g x) = σ g (a x)) :
    kernel.ι (descentDefect p deck hdeck M ρ) ≫ coefficientMap p a ≫ descentDefect p deck hdeck N σ = 0 := by
  apply Pi.hom_ext
  intro g
  have hN : descentDefect p deck hdeck N σ ≫ Pi.π (fun _ : G => Sections p N) g =
      deckOnSections p deck hdeck N σ g - 𝟙 _ := Pi.lift_comp_π _ _
  rw [Category.assoc, Category.assoc, hN, zero_comp, Preadditive.comp_sub, Category.comp_id]
  rw [← coefficientMap_comm p deck hdeck ρ σ a ha g]
  have he : deckOnSections p deck hdeck M ρ g ≫ coefficientMap p a - coefficientMap p a =
      (deckOnSections p deck hdeck M ρ g - 𝟙 _) ≫ coefficientMap p a := by
    rw [Preadditive.sub_comp, Category.id_comp]
  rw [he, ← Category.assoc]
  have hh : descentDefect p deck hdeck M ρ ≫ Pi.π (fun _ : G => Sections p M) g =
      deckOnSections p deck hdeck M ρ g - 𝟙 _ := Pi.lift_comp_π _ _
  rw [← hh, ← Category.assoc, kernel.condition, zero_comp, zero_comp]

/-- An intertwiner induces the pointwise coefficient map on the
descended sheaves. -/
def descendedCoefficientMap {M N : Coeff} (ρ : G →* M ≃ₗ[ℚ] M) (σ : G →* N ≃ₗ[ℚ] N)
    (a : M →ₗ[ℚ] N) (ha : ∀ (g : G) (x : M), a (ρ g x) = σ g (a x)) :
    descendedCoefficients p deck hdeck M ρ ⟶ descendedCoefficients p deck hdeck N σ :=
  kernel.lift _ (kernel.ι (descentDefect p deck hdeck M ρ) ≫ coefficientMap p a)
    (by rw [Category.assoc]; exact descentDefect_comp p deck hdeck ρ σ a ha)

private theorem coefficientMap_split {M N : Coeff} (a : M →ₗ[ℚ] N) (b : N →ₗ[ℚ] M)
    (hb : ∀ x, a (b x) = x) : coefficientMap p b ≫ coefficientMap p a = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change LocallyConstant ((Opens.map p).obj V.unop) N at x
  apply LocallyConstant.ext
  intro v
  exact hb (x v)

/-- A coefficient section that intertwines the finite deck actions
descends to an actual section of sheaves. -/
theorem descendedCoefficientMap_split {M N : Coeff} (ρ : G →* M ≃ₗ[ℚ] M) (σ : G →* N ≃ₗ[ℚ] N)
    (a : M →ₗ[ℚ] N) (ha : ∀ (g : G) (x : M), a (ρ g x) = σ g (a x))
    (b : N →ₗ[ℚ] M) (hb : ∀ (g : G) (x : N), b (σ g x) = ρ g (b x))
    (hs : ∀ x, a (b x) = x) :
    descendedCoefficientMap p deck hdeck σ ρ b hb ≫ descendedCoefficientMap p deck hdeck ρ σ a ha =
      𝟙 _ := by
  apply (cancel_mono (kernel.ι (descentDefect p deck hdeck N σ))).mp
  change (kernel.lift _ _ _ ≫ kernel.lift _ _ _) ≫ kernel.ι _ = _
  simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, Category.id_comp]
  rw [coefficientMap_split p a b hs, Category.comp_id]

end Descent

section ExplicitAverage

open scoped BigOperators

variable {G : Type} [Group G] [Fintype G] {M N : Coeff}
  (ρ : G →* M ≃ₗ[ℚ] M) (σ : G →* N ≃ₗ[ℚ] N)

private def averageIntertwiner (b : N →ₗ[ℚ] M) : N →ₗ[ℚ] M :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, (ρ g⁻¹).toLinearMap.comp (b.comp (σ g).toLinearMap)

private theorem averageIntertwiner_apply (b : N →ₗ[ℚ] M) (x : N) :
    averageIntertwiner ρ σ b x = (Fintype.card G : ℚ)⁻¹ • ∑ g : G, ρ g⁻¹ (b (σ g x)) := by
  simp only [averageIntertwiner, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]

private theorem averageIntertwiner_equivariant (b : N →ₗ[ℚ] M) (h : G) (x : N) :
    averageIntertwiner ρ σ b (σ h x) = ρ h (averageIntertwiner ρ σ b x) := by
  simp only [averageIntertwiner_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_bijective (· * h) (Group.mulRight_bijective h) _ _ fun g => ?_
  rw [σ.map_mul, mul_inv_rev, ρ.map_mul]
  simp only [LinearEquiv.mul_apply]
  have hc (y : M) : ρ h (ρ h⁻¹ y) = y := by
    rw [← LinearEquiv.mul_apply, ← ρ.map_mul, mul_inv_cancel, ρ.map_one]
    rfl
  rw [hc]

private theorem averageIntertwiner_section (a : M →ₗ[ℚ] N) (b : N →ₗ[ℚ] M)
    (ha : ∀ (g : G) (x : M), a (ρ g x) = σ g (a x)) (hb : ∀ x, a (b x) = x) (x : N) :
    a (averageIntertwiner ρ σ b x) = x := by
  simp only [averageIntertwiner_apply, map_smul, map_sum, ha, hb, ← LinearEquiv.mul_apply, ← σ.map_mul,
    inv_mul_cancel, σ.map_one, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have hn : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hn, one_smul]
  rfl

/-- Maschke averaging on the coefficient spaces before descent. -/
theorem exists_equivariantCoefficientSection (a : M →ₗ[ℚ] N)
    (ha : ∀ (g : G) (x : M), a (ρ g x) = σ g (a x)) (h : Function.Surjective a) :
    ∃ b : N →ₗ[ℚ] M, (∀ (g : G) (x : N), b (σ g x) = ρ g (b x)) ∧
      ∀ x, a (b x) = x := by
  obtain ⟨b,hb⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let s := averageIntertwiner ρ σ b
  have hright (x : N) : a (b x) = x := DFunLike.congr_fun hb x
  exact ⟨s,averageIntertwiner_equivariant ρ σ b,averageIntertwiner_section ρ σ a b ha hright⟩

/-- Every surjective rational coefficient map commuting with a finite
transition group splits on the descended sheaves. -/
theorem exists_descendedCoefficientMap_section {U S : TopCat.{0}} (p : U ⟶ S)
    (deck : G → U ≃ₜ U) (hdeck : ∀ (g : G) (x : U), p (deck g x) = p x)
    (a : M →ₗ[ℚ] N) (ha : ∀ (g : G) (x : M), a (ρ g x) = σ g (a x))
    (h : Function.Surjective a) :
    ∃ s, s ≫ descendedCoefficientMap p deck hdeck ρ σ a ha = 𝟙 _ := by
  obtain ⟨s,hs,hr⟩ := exists_equivariantCoefficientSection ρ σ a ha h
  exact ⟨descendedCoefficientMap p deck hdeck σ ρ s hs,
    descendedCoefficientMap_split p deck hdeck ρ σ a ha s hs hr⟩

/-- In the finite-monodromy case every parabolic quotient class lifts to
the parabolic term of the source, without a separate filtration-lift hypothesis. -/
theorem parabolicImage_map_eq_of_finite_coefficients {U S B : TopCat.{0}} (p : U ⟶ S) (j : S ⟶ B)
    (deck : G → U ≃ₜ U) (hdeck : ∀ (g : G) (x : U), p (deck g x) = p x)
    (a : M →ₗ[ℚ] N) (ha : ∀ (g : G) (x : M), a (ρ g x) = σ g (a x))
    (h : Function.Surjective a) :
    (parabolicImage j (descendedCoefficients p deck hdeck M ρ)).map
      (sheafCohomologyMap (descendedCoefficientMap p deck hdeck ρ σ a ha) 1).hom =
      parabolicImage j (descendedCoefficients p deck hdeck N σ) := by
  obtain ⟨s, hs⟩ := exists_descendedCoefficientMap_section ρ σ p deck hdeck a ha h
  exact parabolicImage_map_eq_of_rightInverse j _ s hs

end ExplicitAverage

#print axioms exists_descendedCoefficientMap_section
#print axioms parabolicImage_map_eq_of_finite_coefficients

end

end MumfordUpstream.CurveCoverEquivariantCoefficients
