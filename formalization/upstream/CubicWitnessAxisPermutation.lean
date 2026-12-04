import MumfordUpstream.CubicWitnessAxisChart
import MumfordUpstream.CubicWeightedPoleChart

/-! Permutations exchanging the chosen axis with the first axis in the
cubic normal form. The radial and double-cover coordinates stay fixed. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Polynomial Mumford.Cubic

noncomputable section
set_option maxHeartbeats 200000

local instance : DecidableEq NewtonAxis := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

def witnessAxisPerm (a : NewtonAxis) : Equiv.Perm NewtonAxis := Equiv.swap a .q

def witnessNewtonPerm (a : NewtonAxis) : Equiv.Perm NewtonVariable := Equiv.swap a.coordinate .q

theorem witnessNewtonPerm_z (a : NewtonAxis) : witnessNewtonPerm a .z = .z := by
  cases a <;> decide

theorem witnessNewtonPerm_t (a : NewtonAxis) : witnessNewtonPerm a .t = .t := by
  cases a <;> decide

theorem witnessNewtonPerm_axis (a b : NewtonAxis) :
    witnessNewtonPerm a b.coordinate = (witnessAxisPerm a b).coordinate := by
  cases a <;> cases b <;> decide

theorem witnessAxisPerm_q (a : NewtonAxis) : witnessAxisPerm a .q = a := by
  cases a <;> decide

private theorem axisPerm_involutive (a b : NewtonAxis) : witnessAxisPerm a (witnessAxisPerm a b) = b := by
  cases a <;> cases b <;> decide

private theorem renamedCubic (a : NewtonAxis) (κ : ℂ) :
    MvPolynomial.rename (witnessNewtonPerm a) (cubicFaceMonomial κ) = cubicFaceMonomial κ := by
  simp only [map_mul,MvPolynomial.rename_C,MvPolynomial.rename_X,cubicFaceMonomial]
  cases a
  · rw [show witnessNewtonPerm .p .p = .q by decide,show witnessNewtonPerm .p .q = .p by decide,
      show witnessNewtonPerm .p .r = .r by decide]
    ring
  · rw [show witnessNewtonPerm .q .p = .p by decide,show witnessNewtonPerm .q .q = .q by decide,
      show witnessNewtonPerm .q .r = .r by decide]
  · rw [show witnessNewtonPerm .r .p = .p by decide,show witnessNewtonPerm .r .q = .r by decide,
      show witnessNewtonPerm .r .r = .q by decide]
    ring

theorem rename_witness_normalized (a : NewtonAxis) (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) :
    MvPolynomial.rename (witnessNewtonPerm a) (normalizedLocalPolynomial κ δ f) =
      normalizedLocalPolynomial κ δ (f ∘ witnessAxisPerm a) := by
  classical
  have hAxis (b : NewtonAxis) :
      MvPolynomial.rename (witnessNewtonPerm a) (axisQuartic b (f b)) =
        axisQuartic (witnessAxisPerm a b) (f b) := by
    simp [axisQuartic,witnessNewtonPerm_t,witnessNewtonPerm_axis]
  have hSum : (∑ b, axisQuartic (witnessAxisPerm a b) (f b)) =
      ∑ b, axisQuartic b ((f ∘ witnessAxisPerm a) b) :=
    Fintype.sum_equiv (witnessAxisPerm a) _ _ (fun b => by simp [axisPerm_involutive])
  simp only [normalizedLocalPolynomial,map_add,map_pow,map_mul,MvPolynomial.rename_X,
    MvPolynomial.rename_C,witnessNewtonPerm_z,witnessNewtonPerm_t,renamedCubic,map_sum,hAxis,hSum]

theorem rename_witness_high_order (a : NewtonAxis) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    ∀ d ∈ (MvPolynomial.rename (witnessNewtonPerm a) G).support, d .z = 0 ∧ 5 ≤ ∑ i, d i := by
  intro d hd
  let π := witnessNewtonPerm a
  rw [MvPolynomial.support_rename_of_injective π.injective] at hd
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
  have hE := hG e he
  have hz : (Finsupp.mapDomain π e) .z = e .z := by
    conv_lhs => rw [← witnessNewtonPerm_z a]
    exact Finsupp.mapDomain_apply_of_injective π.injective e .z
  have hs : (∑ i, (Finsupp.mapDomain π e) i) = (∑ i, e i) :=
    Fintype.sum_equiv π.symm _ _ (fun i => by
      nth_rw 1 [← π.apply_symm_apply i]
      exact Finsupp.mapDomain_apply_of_injective π.injective e (π.symm i))
  exact ⟨hz.trans hE.1,hs.symm ▸ hE.2⟩

theorem rename_witness_coeff_zero (a : NewtonAxis) (N : MvPolynomial NewtonVariable ℂ) :
    (MvPolynomial.rename (witnessNewtonPerm a) N).coeff 0 = N.coeff 0 := by
  simpa using MvPolynomial.coeff_rename_mapDomain (witnessNewtonPerm a) (witnessNewtonPerm a).injective N 0

theorem rename_witness_coeff_t (a : NewtonAxis) (N : MvPolynomial NewtonVariable ℂ) :
    (MvPolynomial.rename (witnessNewtonPerm a) N).coeff (Finsupp.single .t 1) =
      N.coeff (Finsupp.single .t 1) := by
  simpa only [Finsupp.mapDomain_single,witnessNewtonPerm_t] using
    MvPolynomial.coeff_rename_mapDomain (witnessNewtonPerm a) (witnessNewtonPerm a).injective N
      (Finsupp.single .t 1)

theorem rename_witness_coeff_q (a : NewtonAxis) (N : MvPolynomial NewtonVariable ℂ) :
    (MvPolynomial.rename (witnessNewtonPerm a) N).coeff (Finsupp.single .q 1) =
      N.coeff (Finsupp.single a.coordinate 1) := by
  have ha : witnessNewtonPerm a a.coordinate = .q := by cases a <;> decide
  simpa only [Finsupp.mapDomain_single,ha] using
    MvPolynomial.coeff_rename_mapDomain (witnessNewtonPerm a) (witnessNewtonPerm a).injective N
      (Finsupp.single a.coordinate 1)

private theorem triangle_any_pair {δ : ℂ} {f : NewtonAxis → ℂ[X]} (hf : QuarticFaceTests δ f)
    (a b : NewtonAxis) (hn : a ≠ b) (u v : ℂ)
    (hu : (f a).derivative.eval u = 0) (hv : (f b).derivative.eval v = 0) :
    δ + (f a).eval u + (f b).eval v ≠ 0 := by
  cases a <;> cases b
  · exact False.elim (hn rfl)
  · exact hf.triangle .pq u v hu hv
  · exact hf.triangle .pr u v hu hv
  · rw [add_right_comm δ]; exact hf.triangle .pq v u hv hu
  · exact False.elim (hn rfl)
  · exact hf.triangle .qr u v hu hv
  · rw [add_right_comm δ]; exact hf.triangle .pr v u hv hu
  · rw [add_right_comm δ]; exact hf.triangle .qr v u hv hu
  · exact False.elim (hn rfl)

theorem witnessQuarticTests_perm {δ : ℂ} {f : NewtonAxis → ℂ[X]} (hf : QuarticFaceTests δ f)
    (a : NewtonAxis) : QuarticFaceTests δ (f ∘ witnessAxisPerm a) := by
  refine ⟨hf.delta_ne_zero,fun b => hf.degree _,fun b => hf.const _,fun b => hf.edge _,?_⟩
  intro pair u v hu hv
  have h : pair.first ≠ pair.second := by cases pair <;> decide
  exact triangle_any_pair hf _ _ (fun h' => h ((witnessAxisPerm a).injective h')) u v hu hv

#print axioms rename_witness_normalized
#print axioms rename_witness_high_order
#print axioms witnessQuarticTests_perm

end
end MumfordUpstream.CubicFacetPoleResidues
