import Mumford.BallPeriods
import Mumford.UnitaryDensity

/-! # A rational translate into the realized open set

The period comparison in §§2.5–2.6 needs an arbitrary marked point to
meet a nonempty analytic open after a rational unitary transformation.
The complex change of basis expresses the supplied Hermitian form in
signature `(1,n)`. All coordinate continuity and transitivity in the
ball are part of the conclusion below.
-/

namespace Mumford.BallPeriods

noncomputable section

open Filter Matrix Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def affineCoordinate (u : Index ι → ℂ) (j : ι) : ℂ := u (.inr j) / u (.inl ())

omit [DecidableEq ι] in
theorem normalized_first_ne (w : ι → ℂ) (hw : radiusSq w < 1) : normalized w (.inl ()) ≠ 0 := by
  simpa [normalized, liftAffine] using Complex.ofReal_ne_zero.mpr (normalization_pos w hw).ne'

omit [DecidableEq ι] in
theorem affineCoordinate_normalized (w : ι → ℂ) (hw : radiusSq w < 1) : affineCoordinate (normalized w) = w := by
  funext i
  have hz := Complex.ofReal_ne_zero.mpr (normalization_pos w hw).ne'
  simp [affineCoordinate, normalized, liftAffine, hz]

/-- A rational isometry moves any marked point into a supplied open set
meeting the ball. The result works in any chosen complex normal form. -/
theorem rational_unitary_hits_affine_open {K : Type*} [Field K] [StarRing K]
    (embedding : K →+* ℂ) (hstar : ∀ a, embedding (star a) = star (embedding a))
    (hdense : DenseRange embedding) (H Hinv : Matrix (Index ι) (Index ι) K)
    (hH : star H = H) (hHi : star Hinv = Hinv) (hHL : H * Hinv = 1) (hHR : Hinv * H = 1)
    (B Bi : Matrix (Index ι) (Index ι) ℂ) (hL : B * Bi = 1) (hR : Bi * B = 1)
    (hform : star B * embedding.mapMatrix H * B = signatureMatrix)
    (x : ι → ℂ) (hx : radiusSq x < 1) (O : Set (ι → ℂ)) (hO : IsOpen O)
    (hpoint : ∃ y ∈ O, radiusSq y < 1) :
    ∃ V : Matrix (Index ι) (Index ι) K, star V * H * V = H ∧
      let u := (Bi * embedding.mapMatrix V * B).mulVec (normalized x)
      u (.inl ()) ≠ 0 ∧ affineCoordinate u ∈ O := by
  obtain ⟨y, hyO, hy⟩ := hpoint
  obtain ⟨W, hW, hWy⟩ := unitary_moves_normalized x y hx hy
  let U := B * W * Bi
  have hU : star U * embedding.mapMatrix H * U = embedding.mapMatrix H := by
    have hstarL : star Bi * star B = 1 := by rw [← star_mul, hL, star_one]
    simp only [U, star_mul]
    calc
      _ = star Bi * (star W * (star B * embedding.mapMatrix H * B) * W) * Bi := by noncomm_ring
      _ = star Bi * signatureMatrix * Bi := by rw [hform, hW]
      _ = (star Bi * star B) * embedding.mapMatrix H * (B * Bi) := by rw [← hform]; noncomm_ring
      _ = _ := by rw [hstarL, hL, one_mul, mul_one]
  let v (M : Matrix (Index ι) (Index ι) ℂ) := (Bi * M * B).mulVec (normalized x)
  have hvU : v U = normalized y := by
    have he : Bi * U * B = W := by
      calc
        _ = (Bi * B) * W * (Bi * B) := by dsimp only [U]; noncomm_ring
        _ = _ := by rw [hR, one_mul, mul_one]
    change (Bi * U * B).mulVec (normalized x) = normalized y
    rw [he]
    exact hWy
  have hv : Continuous v := by
    apply Continuous.matrix_mulVec _ continuous_const
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hc (i : Index ι) : Continuous (fun M => v M i) := (continuous_apply i).comp hv
  have hne : v U (.inl ()) ≠ 0 := hvU ▸ normalized_first_ne y hy
  have har : ContinuousAt (fun M => affineCoordinate (v M)) U := by
    apply continuousAt_pi.mpr
    intro i
    exact (hc (.inr i)).continuousAt.div (hc (.inl ())).continuousAt hne
  have hyU : affineCoordinate (v U) ∈ O := by rw [hvU, affineCoordinate_normalized y hy]; exact hyO
  have hfirst : {M | v M (.inl ()) ≠ 0} ∈ 𝓝 U :=
    (isOpen_compl_singleton.preimage (hc (.inl ()))).mem_nhds hne
  have hsecond : (fun M => affineCoordinate (v M)) ⁻¹' O ∈ 𝓝 U :=
    har.preimage_mem_nhds (hO.mem_nhds hyU)
  have hclose := HermitianDensity.unitary_in_closure embedding hstar hdense H Hinv hH hHi hHL hHR U hU
  obtain ⟨_, h, ⟨V, hV, rfl⟩⟩ := (mem_closure_iff_nhds.mp hclose) _ (inter_mem hfirst hsecond)
  exact ⟨V, hV, h.1, h.2⟩

end

end Mumford.BallPeriods
