import MumfordUpstream.PositiveCochainDerivedDirectImage
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-! Assemble the ordinary, logarithmic and shifted residue terms into a
short exact sequence of cochain complexes. -/

namespace MumfordUpstream.SignedResidueCochainSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage
open scoped ZeroObject

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable {C : Type*} [Category C] [Abelian C]

private def term (K : CochainComplex C ℕ) : ℕ → C
  | 0 => 0
  | n+1 => K.X n

private def diff (K : CochainComplex C ℕ) : ∀ n, term K n ⟶ term K (n+1)
  | 0 => 0
  | n+1 => -K.d n (n+1)

/-- In nonnegative degrees the shift by minus one starts with a zero
term and uses the negative of the original differential. -/
def shiftedResidue (K : CochainComplex C ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (term K) (diff K) (fun n => by
    cases n with
    | zero => exact zero_comp
    | succ n =>
        change (-K.d n (n+1)) ≫ (-K.d (n+1) (n+2)) = 0
        rw [Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,d_comp_d])

theorem shiftedResidue_d_zero (K : CochainComplex C ℕ) :
    (shiftedResidue K).d 0 1 = 0 := by
  change (shiftedResidue K).d 0 (0+1) = diff K 0
  exact CochainComplex.of_d (term K) (diff K) 0

theorem shiftedResidue_d_succ (K : CochainComplex C ℕ) (n : ℕ) :
    (shiftedResidue K).d (n+1) (n+2) = -K.d n (n+1) := by
  change (shiftedResidue K).d (n+1) ((n+1)+1) = diff K (n+1)
  exact CochainComplex.of_d (term K) (diff K) (n+1)

variable (O L K : CochainComplex C ℕ) (ι : O ⟶ L)
  (ρ : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hρ₀ : L.d 0 1 ≫ ρ 0 = 0)
  (hρ : ∀ q, L.d (q+1) (q+2) ≫ ρ (q+1) = ρ q ≫ (-K.d q (q+1)))

private def residueTerm : ∀ q, L.X q ⟶ (shiftedResidue K).X q
  | 0 => 0
  | q+1 => ρ q

def residueMap : L ⟶ shiftedResidue K where
  f := residueTerm L K ρ
  comm' i j h := by
    change i + 1 = j at h
    subst j
    cases i with
    | zero =>
        rw [shiftedResidue_d_zero]
        exact comp_zero.trans hρ₀.symm
    | succ i =>
        rw [shiftedResidue_d_succ]
        exact (hρ i).symm

variable (hιρ : ∀ q, ι.f (q+1) ≫ ρ q = 0)

def sequence : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk ι (residueMap L K ρ hρ₀ hρ) (by
    apply HomologicalComplex.Hom.ext
    funext q
    cases q with
    | zero => exact comp_zero
    | succ q => exact hιρ q)

private theorem zero_target_shortExact {A B : C} (f : A ⟶ B) [IsIso f] :
    (ShortComplex.mk f (0 : B ⟶ 0) (comp_zero)).ShortExact := by
  refine ShortComplex.Splitting.shortExact ?_
  exact
    { r := inv f
      s := 0
      f_r := IsIso.hom_inv_id f
      s_g := (isZero_zero C).eq_of_src _ _
      id := by simp only [comp_zero,add_zero,IsIso.inv_hom_id] }

theorem sequence_shortExact (hι₀ : IsIso (ι.f 0))
    (hRows : ∀ q, (ShortComplex.mk (ι.f (q+1)) (ρ q) (hιρ q)).ShortExact) :
    (sequence O L K ι ρ hρ₀ hρ hιρ).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro q
  cases q with
  | zero =>
      let : IsIso (ι.f 0) := hι₀
      exact zero_target_shortExact (ι.f 0)
  | succ q =>
      exact hRows q

#print axioms residueMap
#print axioms sequence_shortExact

end
end MumfordUpstream.SignedResidueCochainSequence
