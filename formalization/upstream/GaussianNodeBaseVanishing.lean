import Mumford.ComplexCofiniteContinuation
import MumfordUpstream.GaussianNodeSlopeCoordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-! Cofinite tests in the plane, slope and radial parameters detect
every polynomial on the original Weierstrass base. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford Mumford.Cubic Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)

private def normalizedVector (p : IncidenceIndex → ℂ) (c : ℂ) (a : Fin 4 → ℂ) : Fin 5 → ℂ :=
  Fin.lastCases (c * (fixedIncidenceBlock p a Sum.inl * (a 3)^2 * (a 3-1))) a

private theorem continuous_normalizedPolynomial {S : Type*} [TopologicalSpace S]
    (p : IncidenceIndex → ℂ) (q : WeierstrassBase) (c : S → ℂ) (a : S → Fin 4 → ℂ)
    (hc : Continuous c) (ha : ∀ i, Continuous (fun z => a z i)) :
    Continuous (fun z => weierstrassBaseFromNormalizedCoordinates p (c z) (a z) q) := by
  change Continuous (fun z => MvPolynomial.eval (normalizedVector p (c z) (a z)) q)
  apply continuous_mvPolynomial_eval
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [normalizedVector,Fin.lastCases_last]
    have hV (w : ℂ) : Continuous (fun z => fixedIncidenceValue (a z) w) := by
      simp only [fixedIncidenceValue,Algebra.algebraMap_self,RingHom.id_apply]
      fun_prop (disch := exact ha _)
    have hP : Continuous (fun z => fixedIncidenceBlock p (a z) Sum.inl) := by
      unfold fixedIncidenceBlock
      exact continuous_finsetProd _ (fun i _ => hV (p (.inl i)))
    fun_prop (disch := first | exact ha _ | exact hP | exact hc)
  · simpa only [normalizedVector,Fin.lastCases_castSucc] using ha i

private theorem continuous_slopeCoordinates {S : Type*} [TopologicalSpace S]
    (p : IncidenceIndex → ℂ) (s t y u x : S → ℂ)
    (hs : Continuous s) (ht : Continuous t) (hy : Continuous y) (hu : Continuous u) (hx : Continuous x)
    (i : Fin 4) : Continuous (fun z => gaussianNodeSlopeCoordinates p (s z) (t z) (y z) (u z) (x z) i) := by
  fin_cases i <;> simp [gaussianNodeSlopeCoordinates,Algebra.algebraMap_self] <;> fun_prop

private abbrev F (p : IncidenceIndex → ℂ) (q : WeierstrassBase) (c s t y u x : ℂ) : ℂ :=
  weierstrassBaseFromNormalizedCoordinates p c (gaussianNodeSlopeCoordinates p s t y u x) q

private theorem continuous_F {S : Type*} [TopologicalSpace S]
    (p : IncidenceIndex → ℂ) (q : WeierstrassBase) (c s t y u x : S → ℂ)
    (hc : Continuous c) (hs : Continuous s) (ht : Continuous t) (hy : Continuous y)
    (hu : Continuous u) (hx : Continuous x) :
    Continuous (fun z => F p q (c z) (s z) (t z) (y z) (u z) (x z)) :=
  continuous_normalizedPolynomial p q c _ hc (continuous_slopeCoordinates p s t y u x hs ht hy hu hx)

private theorem gaussianNodeSlope_recenter (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (s t a₀ y x : ℂ) (hx : x ≠ 0) :
    gaussianNodeSlopeCoordinates p s t y ((a₀-l p-r p-y)/x) x =
      gaussianNodeSlopeCoordinates p s t (a₀-l p-r p) 0 x := by
  let a := gaussianNodeSlopeCoordinates p s t (a₀-l p-r p) 0 x
  have h₃ : a 3 = s := gaussianNodeSlopeCoordinates_three p _ _ _ _ _
  have h₀ : a 0 = l p+r p+y+((a₀-l p-r p-y)/x)*x := by
    rw [show a 0 = _ from gaussianNodeSlopeCoordinates_zero p _ _ _ _ _,
      div_mul_cancel₀ _ hx]
    change l p+r p+(a₀-l p-r p)+0*x = l p+r p+y+(a₀-l p-r p-y)
    ring
  have h := gaussianNodeSlopeCoordinates_recover p hp a t y _ x
    (gaussianNodeSlope_left p _ _ _ _ _) (gaussianNodeSlope_right p hp _ _ _ _ _) h₀
  rwa [h₃] at h

private theorem vanishing_on_normalized_parameters
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (q : WeierstrassBase)
    (h : ∀ c s : ℂ, c ≠ 0 → s ≠ 0 → s ≠ 1 →
      ∃ badT : Set ℂ, badT.Finite ∧ ∀ t ∉ badT, ∃ y : ℂ,
        ∃ badU : Set ℂ, badU.Finite ∧ ∀ u ∉ badU, ∃ badX : Set ℂ, badX.Finite ∧
          ∀ x ∉ badX, F p q c s t y u x = 0) :
    ∀ c s t a₀ x : ℂ, F p q c s t (a₀-l p-r p) 0 x = 0 := by
  intro c s t a₀ x
  apply continuous_eq_zero_of_cofinite
    (f := fun c' => F p q c' s t (a₀-l p-r p) 0 x) (by apply continuous_F <;> fun_prop)
    (Set.finite_singleton 0) _ c
  intro c' hc
  apply continuous_eq_zero_of_cofinite
    (f := fun s' => F p q c' s' t (a₀-l p-r p) 0 x) (by apply continuous_F <;> fun_prop)
    ((Set.finite_singleton (1 : ℂ)).insert 0) _ s
  intro s' hs
  have hs₀ : s' ≠ 0 := fun he => hs (Or.inl he)
  have hs₁ : s' ≠ 1 := fun he => hs (Or.inr he)
  obtain ⟨badT,hT,hT'⟩ := h c' s' (fun h => hc h) hs₀ hs₁
  apply continuous_eq_zero_of_cofinite
    (f := fun t' => F p q c' s' t' (a₀-l p-r p) 0 x) (by apply continuous_F <;> fun_prop) hT _ t
  intro t' ht
  obtain ⟨y,badU,hU,hU'⟩ := hT' t' ht
  have hAll (u x : ℂ) : F p q c' s' t' y u x = 0 := by
    apply continuous_eq_zero_of_cofinite
      (f := fun u' => F p q c' s' t' y u' x) (by apply continuous_F <;> fun_prop) hU _ u
    intro u' hu
    obtain ⟨badX,hX,hX'⟩ := hU' u' hu
    exact continuous_eq_zero_of_cofinite
      (f := fun x' => F p q c' s' t' y u' x') (by apply continuous_F <;> fun_prop) hX hX' x
  apply continuous_eq_zero_of_cofinite
    (f := fun x' => F p q c' s' t' (a₀-l p-r p) 0 x') (by apply continuous_F <;> fun_prop)
    (Set.finite_singleton 0) _ x
  intro x' hx
  have H := hAll ((a₀-l p-r p-y)/x') x'
  dsimp only [F] at H ⊢
  rw [gaussianNodeSlope_recenter p hp _ _ _ _ _ (fun he => hx he)] at H
  exact H

private theorem zero_on_normalizedCoordinates_implies_eq_zero
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (q : WeierstrassBase)
    (h : ∀ c s t a₀ x : ℂ, F p q c s t (a₀-l p-r p) 0 x = 0) : q = 0 := by
  have evalAt (a : Fin 4 → ℂ) (w : ℂ)
      (hP : fixedIncidenceBlock p a Sum.inl ≠ 0) (hS : a 3 ≠ 0) (hS₁ : a 3 ≠ 1) :
      MvPolynomial.eval (Fin.lastCases w a) q = 0 := by
    let x := fixedIncidenceValue a (l p)
    let t := fixedIncidenceValue a (r p) / x
    let d := fixedIncidenceBlock p a Sum.inl * (a 3)^2 * (a 3-1)
    have hx : x ≠ 0 := Finset.prod_ne_zero_iff.mp hP 0 (Finset.mem_univ _)
    have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero hP (pow_ne_zero 2 hS)) (sub_ne_zero.mpr hS₁)
    have hx' : fixedIncidenceValue a (r p) = t*x := (div_mul_cancel₀ _ hx).symm
    have h₀ : a 0 = algebraMap ℂ ℂ (l p+r p) + (a 0-l p-r p) + 0*x := by
      simp only [Algebra.algebraMap_self,RingHom.id_apply,zero_mul,add_zero]
      ring
    have hA := gaussianNodeSlopeCoordinates_recover p hp a t (a 0-l p-r p) 0 x rfl hx' h₀
    have hV := h (w/d) (a 3) t (a 0) x
    dsimp only [F] at hV
    rw [hA] at hV
    change MvPolynomial.eval (Fin.lastCases (w/d*d) a) q = 0 at hV
    rwa [div_mul_cancel₀ _ hd] at hV
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  let v (a₂ s : ℂ) : Fin 5 → ℂ := Fin.lastCases (z 4) ![z 0,z 1,a₂,s]
  have hz : v (z 2) (z 3) = z := by funext i; fin_cases i <;> rfl
  rw [← hz]
  have hCont (a₂ s : ℂ → ℂ) (ha : Continuous a₂) (hs : Continuous s) :
      Continuous (fun x => MvPolynomial.eval (v (a₂ x) (s x)) q) := by
    apply continuous_mvPolynomial_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [v,Fin.lastCases_last] using (continuous_const : Continuous (fun _ : ℂ => z 4))
    · simp only [v,Fin.lastCases_castSucc]
      fin_cases j
      · exact continuous_const
      · exact continuous_const
      · exact ha
      · exact hs
  apply continuous_eq_zero_of_cofinite
    (f := fun s => MvPolynomial.eval (v (z 2) s) q)
    (hCont _ _ continuous_const continuous_id)
    ((Set.finite_singleton (1 : ℂ)).insert 0) _ (z 3)
  intro s hs
  let e (i : Fin 4) := p (.inl i)
  let roots (i : Fin 4) := (e i)^3-z 0*(e i)^2+z 1*e i
  apply continuous_eq_zero_of_cofinite
    (f := fun a₂ => MvPolynomial.eval (v a₂ s) q)
    (hCont _ _ continuous_id continuous_const)
    (Set.finite_range roots) _ (z 2)
  intro a₂ ha₂
  apply evalAt
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    intro hZ
    apply ha₂
    refine ⟨i,?_⟩
    change (e i)^3-z 0*(e i)^2+z 1*e i-a₂ = 0 at hZ
    exact sub_eq_zero.mp hZ
  · exact fun he => hs (Or.inl he)
  · exact fun he => hs (Or.inr he)

/-- A polynomial that vanishes through the three cofinite choices of
the marked conic vanishes on the base of the original double cover. -/
theorem weierstrassPolynomial_eq_zero_of_cofinite_nodeSlopeValues
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (q : WeierstrassBase)
    (h : ∀ c s : ℂ, c ≠ 0 → s ≠ 0 → s ≠ 1 →
      ∃ badT : Set ℂ, badT.Finite ∧ ∀ t ∉ badT, ∃ y : ℂ,
        ∃ badU : Set ℂ, badU.Finite ∧ ∀ u ∉ badU, ∃ badX : Set ℂ, badX.Finite ∧
          ∀ x ∉ badX, F p q c s t y u x = 0) : q = 0 :=
  zero_on_normalizedCoordinates_implies_eq_zero p hp q (vanishing_on_normalized_parameters p hp q h)

#print axioms weierstrassPolynomial_eq_zero_of_cofinite_nodeSlopeValues

end
end MumfordUpstream.GaussianWeierstrassScheme
