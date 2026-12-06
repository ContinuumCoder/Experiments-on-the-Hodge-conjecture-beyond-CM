import MumfordUpstream.StratifiedProductDeckTransport
import MumfordUpstream.StratifiedProductTotalClassTransport

/-! Marked fibre transport preserves the specified global class and
conjugates the actual deck operator on rational Betti cohomology. -/

namespace MumfordUpstream.StratifiedProductFiber

open CategoryTheory TopologicalSpace
open Mumford.FiberBettiStalk
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev pull {X Y : TopCat.{0}} (j : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q j n

variable {X S : TopCat.{0}} {f : X ⟶ S} {R : Set X} {s : S} {V : Opens S}
  (C : StratifiedProductChart f R s V)

private abbrev E (t : V) : TopCat.of (fiberSpace f s) ≅ TopCat.of (fiberSpace f t.val) :=
  TopCat.isoOfHomeo (C.fibreHomeomorph t.property)

abbrev fibreTransportIso (a b : V) : TopCat.of (fiberSpace f a.val) ≅ TopCat.of (fiberSpace f b.val) :=
  (E C a).symm ≪≫ E C b

theorem fibreTransportIso_regular (a b : V) (x : fiberSpace f a.val) :
    ((fibreTransportIso C a b).hom x).val ∈ R ↔ x.val ∈ R := by
  let y := (C.fibreHomeomorph a.property).symm x
  change (C.fibreHomeomorph b.property y).val ∈ R ↔ _
  rw [C.fibreHomeomorph_regular]
  have h := C.fibreHomeomorph_regular a.property y
  rw [show C.fibreHomeomorph a.property y = x from Homeomorph.apply_symm_apply _ _] at h
  exact h.symm

private def incl (a : V) : TopCat.of (fiberSpace f a.val) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

theorem fibreTransportIso_restrict {a b : V} (p : Path a b) (n : ℕ)
    (κ : Basic.singularCohomology Q X n) :
    pull (fibreTransportIso C a b).hom n (pull (incl b) n κ) =
      pull (incl a) n κ := by
  have h := fibre_pullbacks_total_class_eq C p n κ
  let F := Functor.singularCohomologyFunctor Q n
  let e := F.mapIso (E C a).op
  apply e.toLinearEquiv.injective
  have h₁ : (E C a).hom ≫ (fibreTransportIso C a b).hom = (E C b).hom :=
    (E C a).hom_inv_id_assoc _
  change pull (E C a).hom n (pull (fibreTransportIso C a b).hom n (pull (incl b) n κ)) = _
  rw [← ConcreteCategory.comp_apply,← Functor.singularCohomologyPullback_comp,h₁]
  exact h.symm

theorem fibreTransportIso_deck (d : X ⟶ X) (hd : ∀ x, f (d x) = f x)
    {a b : V} (p : Path a b) (n : ℕ)
    (x : Basic.singularCohomology Q (TopCat.of (fiberSpace f b.val)) n) :
    pull (fibreTransportIso C a b).hom n (pull (fibreAction d hd b.val) n x) =
      pull (fibreAction d hd a.val) n (pull (fibreTransportIso C a b).hom n x) := by
  let e := E C a
  let e' := E C b
  let d₀ := fibreAction d hd a.val
  let d₁ := fibreAction d hd b.val
  let g := (fibreTransportIso C a b).hom
  have h₀ : e.inv ≫ conjugateFibreAction C d hd a ≫ e'.hom = d₀ ≫ g := by
    change e.inv ≫ (e.hom ≫ d₀ ≫ e.inv) ≫ e'.hom = _
    simp only [Category.assoc,e.inv_hom_id_assoc,g,Iso.trans_hom,Iso.symm_hom]
    rfl
  have h₁ : e.inv ≫ conjugateFibreAction C d hd b ≫ e'.hom = g ≫ d₁ := by
    change e.inv ≫ (e'.hom ≫ d₁ ≫ e'.inv) ≫ e'.hom = _
    simp only [Category.assoc,e'.inv_hom_id,Category.comp_id,g,Iso.trans_hom,Iso.symm_hom]
    rfl
  have hC := conjugateFibreAction_betti_eq C d hd p n
  have hEq : pull (g ≫ d₁) n = pull (d₀ ≫ g) n := by
    rw [← h₀,← h₁]
    simp only [Functor.singularCohomologyPullback_comp,hC]
  simpa only [Functor.singularCohomologyPullback_comp,ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom hEq x

#print axioms fibreTransportIso_restrict
#print axioms fibreTransportIso_deck

end
end MumfordUpstream.StratifiedProductFiber
