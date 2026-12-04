import Mumford.AffinePunctureCover
import Mathlib.Analysis.Complex.Basic

/-! A shear of real coordinates puts any finite set of distinct complex
punctures in the position required by the slit cover. -/

namespace Mumford.AffinePunctureCover

open Set
open scoped Pointwise

noncomputable section

set_option maxHeartbeats 600000

private theorem Finset.exists_pos_lt_all (s : Finset ℝ)
    (hs : ∀ x ∈ s, 0 < x) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, d < x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨d,hd,h⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    have hx₀ := hs x (Finset.mem_insert_self x s)
    refine ⟨min d (x / 2),lt_min hd (by positivity),?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (min_le_right _ _).trans_lt (half_lt_self hx₀)
    · exact (min_le_left _ _).trans_lt (h y hy)

private theorem Finset.exists_lt_all (s : Finset ℝ) : ∃ d : ℝ, ∀ x ∈ s, d < x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨min d (x - 1),?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (min_le_right _ _).trans_lt (sub_lt_self _ zero_lt_one)
    · exact (min_le_left _ _).trans_lt (h y hy)

private def complexShear (t : ℝ) : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re + t * z.im, z.im)
  invFun x := ⟨x.1 - t * x.2, x.2⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv x := by apply Prod.ext <;> simp
  continuous_toFun := (Complex.continuous_re.add (continuous_const.mul Complex.continuous_im)).prodMk
    Complex.continuous_im
  continuous_invFun := by
    let v (a : ℝ × ℝ) := (a.1 - t*a.2,a.2)
    have hv : Continuous v := (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk continuous_snd
    exact Complex.equivRealProdCLM.symm.continuous.comp hv

/-- Every distinct finite set of punctures can be put in separated
columns by a real affine change of complex-plane coordinates. -/
theorem exists_separatedPunctureHomeomorph {ι : Type} [Finite ι]
    (z : ι → ℂ) (hz : Function.Injective z) :
    ∃ (P : Punctures ι) (e : ℂ ≃ₜ ℝ × ℝ), ∀ i, e (z i) = (P.x i,P.y i) := by
  classical
  let := Fintype.ofFinite ι
  let pole (p : ι × ι) := ((z p.2).re - (z p.1).re) / ((z p.1).im - (z p.2).im)
  obtain ⟨t,ht⟩ := (Set.finite_range pole).exists_notMem
  let e := complexShear t
  let x (i : ι) := (e (z i)).1
  let y (i : ι) := (e (z i)).2
  have hx : Function.Injective x := by
    intro i j h
    by_contra hij
    change (z i).re + t * (z i).im = (z j).re + t * (z j).im at h
    have h₀ : (z i).im - (z j).im ≠ 0 := by
      intro he
      have hIm := sub_eq_zero.mp he
      have hRe : (z i).re = (z j).re := by rw [hIm] at h; exact add_right_cancel h
      exact hij (hz (Complex.ext hRe hIm))
    have he : t = pole (i,j) := by
      change t = ((z j).re - (z i).re) / ((z i).im - (z j).im)
      apply (eq_div_iff h₀).mpr
      nlinarith only [h]
    exact ht ⟨(i,j),he.symm⟩
  let pairs := Finset.univ.filter (fun p : ι × ι => p.1 ≠ p.2)
  let gaps := pairs.image (fun p => |x p.1 - x p.2| / 2)
  obtain ⟨d,hd,hgap⟩ := Finset.exists_pos_lt_all gaps (by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    have hn : x p.1 ≠ x p.2 := fun h => (Finset.mem_filter.mp hp).2 (hx h)
    have hpos : 0 < |x p.1 - x p.2| := abs_pos.mpr (sub_ne_zero.mpr hn)
    positivity)
  obtain ⟨b,hb⟩ := Finset.exists_lt_all (Finset.univ.image y)
  refine ⟨⟨x,y,fun _ => d,fun _ => hd,?_,b,fun i => hb (y i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩,
    e,fun i => rfl⟩
  intro i j hij
  have hsep := hgap (|x i - x j| / 2)
    (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩)
  apply Set.disjoint_left.mpr
  intro v hv hw
  change x i - d < v ∧ v < x i + d at hv
  change x j - d < v ∧ v < x j + d at hw
  have hSmall : |x i - x j| < 2*d := abs_lt.mpr ⟨by linarith [hv.1,hw.2],by linarith [hv.2,hw.1]⟩
  linarith

/-- The slit-cover model and the actual complex-plane complement are
homeomorphic. -/
theorem exists_puncturedPlaneHomeomorph {ι : Type} [Finite ι]
    (z : ι → ℂ) (hz : Function.Injective z) :
    ∃ P : Punctures ι, Nonempty (((Set.range z)ᶜ : Set ℂ) ≃ₜ puncturedPlane P) := by
  obtain ⟨P,e,he⟩ := exists_separatedPunctureHomeomorph z hz
  refine ⟨P,⟨e.subtype (fun a => ?_)⟩⟩
  change a ∉ Set.range z ↔ e a ∉ Set.range (fun i => (P.x i,P.y i))
  apply not_congr
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i, (he i).symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,e.injective ((he i).trans hi)⟩

#print axioms exists_puncturedPlaneHomeomorph

end
end Mumford.AffinePunctureCover
