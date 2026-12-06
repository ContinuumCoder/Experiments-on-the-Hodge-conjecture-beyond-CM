import Mumford.CubicFiniteJetCenterTransport

/-! A finite-order center transported by a tangent-to-identity map specializes along any surjective coefficient map commuting with that transport. -/

namespace Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {R : Type*} [CommRing R] (I K : Ideal R) (φ : R →+* R)

/-- The inverse of the tangent map on finite jets preserves any ideal
that the original tangent map preserves. -/
theorem of_tangent_preimage_jet_mem (h : ∀ x, φ x - x ∈ I^2)
    (hStable : ∀ x ∈ K, φ x ∈ K) : ∀ n : ℕ, ∀ f ∈ K, ∃ g ∈ K, φ g - f ∈ I^n := by
  intro n
  induction n with
  | zero => intro f _; exact ⟨0,Ideal.zero_mem _,by simp⟩
  | succ n ih =>
    intro f hf
    obtain ⟨g,hg,hError⟩ := ih f hf
    let e := φ g - f
    have he : e ∈ K := Ideal.sub_mem K (hStable g hg) hf
    refine ⟨g-e,Ideal.sub_mem K hg he,?_⟩
    have hNew := (I^(n+1)).neg_mem (of_tangent_raise_order I φ h n e hError)
    have hEq : φ (g-e) - f = -(φ e-e) := by
      rw [map_sub]
      simp only [e]
      ring
    rwa [hEq]

variable {S : Type*} [CommRing S]

/-- The transported thick center commutes with specialization. The
finite-jet inverse is applied inside the specialization kernel. -/
theorem tangentCenter_map_comap_specialization (J : Ideal R) (h : ∀ x, φ x - x ∈ I^2)
    (n : ℕ) (hJ : I^n ≤ J) (f : R →+* S) (hf : Function.Surjective f)
    (ψ : S →+* S) (hComm : f.comp φ = ψ.comp f) :
    (J.comap φ).map f = (J.map f).comap ψ := by
  have hF (x : R) : f (φ x) = ψ (f x) := RingHom.congr_fun hComm x
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change ψ (f x) ∈ J.map f
    rw [← hF]
    exact Ideal.mem_map_of_mem f hx
  · intro y hy
    obtain ⟨x,rfl⟩ := hf y
    have hx : f (φ x) ∈ J.map f := by
      rw [hF]
      exact hy
    obtain ⟨z,hz,hfz⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hx
    let d := φ x - z
    have hd : d ∈ RingHom.ker f := by
      change f (φ x - z) = 0
      rw [map_sub,hfz,sub_self]
    have hStable (v : R) (hv : v ∈ RingHom.ker f) : φ v ∈ RingHom.ker f := by
      change f (φ v) = 0
      rw [hF,RingHom.mem_ker.mp hv,map_zero]
    obtain ⟨t,ht,htd⟩ := of_tangent_preimage_jet_mem I (RingHom.ker f) φ h hStable n d hd
    have htJ : φ (x-t) ∈ J := by
      have hyJ := Ideal.sub_mem J hz (hJ htd)
      have hEq : z - (φ t - d) = φ (x-t) := by
        rw [map_sub]
        dsimp only [d]
        ring
      rwa [hEq] at hyJ
    have hxt := Ideal.mem_map_of_mem f (show x-t ∈ J.comap φ from htJ)
    rwa [map_sub,RingHom.mem_ker.mp ht,sub_zero] at hxt

#print axioms of_tangent_preimage_jet_mem
#print axioms tangentCenter_map_comap_specialization

end
end Mumford.Cubic.Toric
