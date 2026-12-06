import MumfordUpstream.PrincipalLogNumeratorGenerators

/-! In transverse degree zero, the Cartier log numerator is a
multiple of the defining equation, so its fraction is regular. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open Mumford.Cubic KaehlerDifferential Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {A ι : Type} [CommRing A] [Algebra ℂ A]

theorem regularLogNumerator_degreeZero_surjective (b : Basis ι A Ω[A⁄ℂ]) (i : ι)
    (g : A) (hg : D ℂ A g = b i) :
    Function.Surjective (fun a : ⋀[A]^0 Ω[A⁄ℂ] => regularLogNumerator 0 g a) := by
  intro w
  let e₀ := exteriorPower.zeroEquiv A Ω[A⁄ℂ]
  let e₁ := exteriorPower.oneEquiv A Ω[A⁄ℂ]
  let a := e₀ w.val
  let unitForm : ⋀[A]^0 Ω[A⁄ℂ] := exteriorPower.ιMulti A 0 (fun j => Fin.elim0 j)
  have hv : w.val = a • unitForm := by
    apply e₀.injective
    rw [map_smul]
    change a = a * e₀ unitForm
    rw [exteriorPower.zeroEquiv_ιMulti,mul_one]
  obtain ⟨c,hc⟩ := (mem_logNumeratorLattice 0 g w.val).mp w.property
  have h₁ : logNumeratorMap 0 g w.val = g • c := Subtype.ext hc
  have hUnit : e₁ (logNumeratorMap 0 g unitForm) = b i := by
    rw [logNumeratorMap_ιMulti, exteriorPower.oneEquiv_ιMulti]
    exact hg
  have ha := congrArg e₁ h₁
  rw [hv, map_smul, map_smul, map_smul, hUnit] at ha
  have h := congrArg (fun v => b.repr v i) ha
  have hCoeff : a = g * b.repr (e₁ c) i := by
    change (b.repr (a • b i)) i = (b.repr (g • e₁ c)) i at h
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_eq_same,
      mul_one] using h
  refine ⟨b.repr (e₁ c) i • unitForm,Subtype.ext ?_⟩
  change g • (b.repr (e₁ c) i • unitForm) = w.val
  rw [smul_smul, ← hCoeff, ← hv]

#print axioms regularLogNumerator_degreeZero_surjective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
