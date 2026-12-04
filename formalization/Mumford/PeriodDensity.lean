import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # The density argument for period transport

An imaginary quadratic coefficient field is dense in the complex plane.
A subgroup whose closure contains an identity neighborhood in a connected
group is dense. Given a transitive continuous period action, density then
allows a rational translate of any period to enter the realized open set.
-/

namespace Mumford.PeriodDensity

open Topology

theorem dense_embedding_of_nonreal (K : IntermediateField ℚ ℂ) (x : K)
    (hx : (x : ℂ).im ≠ 0) : DenseRange (fun a : K => (a : ℂ)) := by
  let f (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * (x : ℂ)
  have hf : Continuous f := by
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨(z.re - (z.im / (x : ℂ).im) * (x : ℂ).re, z.im / (x : ℂ).im), ?_⟩
    apply Complex.ext <;> simp [f, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, hx]
  have hrat : DenseRange (fun r : ℚ => (r : ℝ)) := Rat.denseRange_cast
  have hd := hsurj.denseRange.comp (hrat.prodMap hrat) hf
  apply hd.mono
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine ⟨(a : K) + (b : K) * x, by simp [f]⟩

/-- Scalar density gives matrix density in the entrywise topology. -/
theorem dense_matrix_map {α β ι κ : Type*} [TopologicalSpace β] {f : α → β}
    (hf : DenseRange f) : DenseRange (fun A : Matrix ι κ α => A.map f) :=
  DenseRange.piMap fun _ : ι => DenseRange.piMap fun _ : κ => hf

/-- If the closure contains an identity neighborhood then it contains the
entire connected group. -/
theorem dense_of_identity_neighborhood {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G] (D : Subgroup G)
    (h : closure (D : Set G) ∈ 𝓝 (1 : G)) : Dense (D : Set G) := by
  let C := D.topologicalClosure
  have hopen : IsOpen (C : Set G) := C.isOpen_of_mem_nhds h
  exact dense_iff_closure_eq.mpr
    (IsClopen.eq_univ ⟨isClosed_closure, hopen⟩ ⟨1, C.one_mem⟩)

/-- The paper uses this with the orbit map of a fixed period and the
analytic open covered by the family of cyclic covers. -/
theorem dense_hits_open_orbit {G Y : Type*} [TopologicalSpace G] [TopologicalSpace Y]
    (D : Set G) (hD : Dense D) (orbit : G → Y) (hcontinuous : Continuous orbit)
    (hsurj : Function.Surjective orbit) (O : Set Y) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ g ∈ D, orbit g ∈ O := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨g, rfl⟩ := hsurj y
  obtain ⟨d, hd, hDO⟩ := hD.exists_mem_open (hO.preimage hcontinuous) ⟨g, hy⟩
  exact ⟨d, hd, hDO⟩

end Mumford.PeriodDensity
