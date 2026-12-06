import MumfordUpstream.PositiveShortExactCochainSequence
import MumfordUpstream.PositiveCochainShiftComponent

/-! The signed residue and its exact rows are functorial in an
identification of the closed differential complex. -/

namespace MumfordUpstream.SignedResidueCochainSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {C : Type*} [Category C] [Abelian C]
  {O L K K' : CochainComplex C ℕ} (e : K ≅ K') (i : O ⟶ L)
  (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)

def residueClosedTransport (q : ℕ) : L.X (q+1) ⟶ K'.X q :=
  r q ≫ e.hom.f q

theorem residueClosedTransport_atZero (h₀ : L.d 0 1 ≫ r 0 = 0) :
    L.d 0 1 ≫ residueClosedTransport e r 0 = 0 := by
  rw [residueClosedTransport,← Category.assoc,h₀,zero_comp]

theorem residueClosedTransport_signed
    (h : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1))) (q : ℕ) :
    L.d (q+1) (q+2) ≫ residueClosedTransport e r (q+1) =
      residueClosedTransport e r q ≫ (-K'.d q (q+1)) := by
  have he : (-K.d q (q+1)) ≫ e.hom.f (q+1) = e.hom.f q ≫ (-K'.d q (q+1)) := by
    rw [Preadditive.neg_comp,Preadditive.comp_neg,e.hom.comm]
  rw [residueClosedTransport,residueClosedTransport,← Category.assoc,h,Category.assoc,he,Category.assoc]

theorem residueClosedTransport_annihilate (h : ∀ q, i.f (q+1) ≫ r q = 0) (q : ℕ) :
    i.f (q+1) ≫ residueClosedTransport e r q = 0 := by
  rw [residueClosedTransport,← Category.assoc,h,zero_comp]

theorem residueClosedTransport_shortExact (h : ∀ q, i.f (q+1) ≫ r q = 0) (q : ℕ)
    (hx : (ShortComplex.mk (i.f (q+1)) (r q) (h q)).ShortExact) :
    (ShortComplex.mk (i.f (q+1)) (residueClosedTransport e r q)
      (residueClosedTransport_annihilate e i r h q)).ShortExact := by
  let s := (HomologicalComplex.eval C (.up ℕ) q).mapIso e
  let u := ShortComplex.mk (i.f (q+1)) (r q) (h q)
  let v := ShortComplex.mk (i.f (q+1)) (residueClosedTransport e r q)
    (residueClosedTransport_annihilate e i r h q)
  have w : u ≅ v := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) s
    (by simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)
    (by simp only [Iso.refl_hom,Category.id_comp]; rfl)
  exact ShortComplex.shortExact_of_iso w hx

#print axioms residueClosedTransport_signed
#print axioms residueClosedTransport_shortExact

end
end MumfordUpstream.SignedResidueCochainSequence

