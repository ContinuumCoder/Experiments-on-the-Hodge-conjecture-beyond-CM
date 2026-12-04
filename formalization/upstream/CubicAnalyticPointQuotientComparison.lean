import MumfordUpstream.CubicAnalyticPoleQuotient
import Mumford.CubicPoleComparison

/-! # Identification of point quotients on the holomorphic local rings -/

namespace MumfordUpstream.CubicAnalyticJets

open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open Mumford.Cubic Mumford.PointDirectImage

noncomputable section

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def coveringCoordinateGerm : originIdeal 5 :=
  ⟨coordinate 5 (Fin.last 4), mem_originIdeal.mpr (coordinate_value 5 _)⟩

variable {Q : Type*} [AddCommGroup Q] [Module ℂ Q]

theorem pointJetKernel_le_ker_of_annihilation
    (q : originIdeal 5 →ₗ[ℂ] Q) (hz : q coveringCoordinateGerm = 0)
    (hsq : ∀ a : originIdeal 5, a.val ∈ (originIdeal 5) ^ 2 → q a = 0) : pointJetKernel ≤ q.ker := by
  intro a ha
  change a.val ∈ Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2 at ha
  obtain ⟨b, c, hc, hsum⟩ := Ideal.mem_span_singleton_sup.mp ha
  let b₀ := valueHom 0 b
  let z := coordinate 5 (Fin.last 4)
  let d := (b - algebraMap ℂ (OriginGerm 5) b₀) * z + c
  have hb : b - algebraMap ℂ (OriginGerm 5) b₀ ∈ originIdeal 5 := by simp [b₀]
  have hd : d ∈ (originIdeal 5) ^ 2 := by
    apply Ideal.add_mem _ _ hc
    rw [pow_two]
    exact Ideal.mul_mem_mul hb coveringCoordinateGerm.property
  have hle : (originIdeal 5) ^ 2 ≤ originIdeal 5 := by rw [pow_two]; exact Ideal.mul_le_right
  let v : originIdeal 5 := ⟨d, hle hd⟩
  have he : b₀ • coveringCoordinateGerm + v = a := by
    apply Subtype.ext
    change b₀ • z + d = a.val
    rw [Algebra.smul_def, ← hsum]
    dsimp only [d, z]
    ring
  rw [LinearMap.mem_ker, ← he, map_add, map_smul, hz, hsq v hd, smul_zero, add_zero]

/-- A surjective four-dimensional quotient of the maximal ideal which
annihilates its square and the covering coordinate has the native jet kernel. -/
theorem analyticPointQuotient_ker [FiniteDimensional ℂ Q]
    (q : originIdeal 5 →ₗ[ℂ] Q) (hq : Function.Surjective q) (hdim : Module.finrank ℂ Q = 4)
    (hz : q coveringCoordinateGerm = 0)
    (hsq : ∀ a : originIdeal 5, a.val ∈ (originIdeal 5) ^ 2 → q a = 0) : q.ker = pointJetKernel := by
  have hle := pointJetKernel_le_ker_of_annihilation q hz hsq
  let qbar := pointJetKernel.liftQ q hle
  have hs : Function.Surjective qbar := by
    intro y
    obtain ⟨x, hx⟩ := hq y
    exact ⟨Submodule.Quotient.mk x, hx⟩
  let : FiniteDimensional ℂ (originIdeal 5 ⧸ pointJetKernel) :=
    FiniteDimensional.of_injective pointJetQuotientEquiv.toLinearMap pointJetQuotientEquiv.injective
  have hi : Function.Injective qbar :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (pointJetQuotient_finrank.trans hdim.symm)).mpr hs
  apply le_antisymm _ hle
  intro a ha
  have hq₀ : qbar (Submodule.Quotient.mk a) = 0 := ha
  exact (Submodule.Quotient.mk_eq_zero _).mp (hi (hq₀.trans (map_zero qbar).symm))

/-- The same criterion identifies the kernel on actual meromorphic
double poles with the four analytic first derivatives. -/
theorem analyticDoublePoleQuotient_zero_iff [FiniteDimensional ℂ Q] {f : OriginGerm 5} (hf : f ≠ 0)
    (q : doublePoleSpace f →ₗ[ℂ] Q) (hq : Function.Surjective q) (hdim : Module.finrank ℂ Q = 4)
    (hz : q (numeratorToDoublePole hf coveringCoordinateGerm) = 0)
    (hsq : ∀ a : originIdeal 5, a.val ∈ (originIdeal 5) ^ 2 → q (numeratorToDoublePole hf a) = 0)
    (p : doublePoleSpace f) : q p = 0 ↔ doublePoleJet hf p = 0 := by
  obtain ⟨a, rfl⟩ := (numeratorToDoublePole hf).surjective p
  let q' := q.comp (numeratorToDoublePole hf).toLinearMap
  have h := analyticPointQuotient_ker q' (hq.comp (numeratorToDoublePole hf).surjective) hdim hz hsq
  change q' a = 0 ↔ _
  rw [← LinearMap.mem_ker, h, ← pointJet_ker, LinearMap.mem_ker, doublePoleJet_on_numerator]

/-- With the local Milnor filtration and strict monodromy as inputs, the
point direct image detects exactly the four analytic jets used by localization. -/
theorem analyticDoublePoleQuotient_zero_iff_of_monodromy
    {H : Type*} [AddCommGroup H] [Module ℂ H] {f : OriginGerm 5} (hf : f ≠ 0)
    (G : ℤ → Submodule ℂ H) (N : Module.End ℂ H) (hG : Antitone G) (h4 : G 4 = ⊥)
    [FiniteDimensional ℂ (G 3)] (h3 : Module.finrank ℂ (G 3) = 4)
    (hstrict : N.range ⊓ G 3 = (G 4).map N)
    (q : doublePoleSpace f →ₗ[ℂ] level (monodromyQuotientFiltration G N) 1)
    (hq : Function.Surjective q)
    (hz : q (numeratorToDoublePole hf coveringCoordinateGerm) = 0)
    (hsq : ∀ a : originIdeal 5, a.val ∈ (originIdeal 5) ^ 2 → q (numeratorToDoublePole hf a) = 0)
    (a : doublePoleSpace f) : q a = 0 ↔ doublePoleJet hf a = 0 := by
  let e := monodromyQuotientFiltration_fourEquiv N h4 hstrict
  let r := levelOneEquiv (monodromyQuotientFiltration G N)
    (monodromyQuotientFiltration_antitone G N hG) (monodromyQuotientFiltration_five N h4)
  let u := r.trans e.symm
  let : FiniteDimensional ℂ (level (monodromyQuotientFiltration G N) 1) :=
    FiniteDimensional.of_injective u.toLinearMap u.injective
  exact analyticDoublePoleQuotient_zero_iff hf q hq (u.finrank_eq.trans h3) hz hsq a

#print axioms analyticPointQuotient_ker
#print axioms analyticDoublePoleQuotient_zero_iff
#print axioms analyticDoublePoleQuotient_zero_iff_of_monodromy

end

end MumfordUpstream.CubicAnalyticJets
