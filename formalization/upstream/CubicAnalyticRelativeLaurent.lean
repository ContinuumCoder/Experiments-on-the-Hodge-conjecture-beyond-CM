import OAI.AlgebraicGeometry.Comparison.Betti.HomogeneousLaurent

/-! # Holomorphic Laurent normalization with unscaled base coordinates -/

namespace MumfordUpstream.CubicAnalyticRelativeLaurent

open TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open Laurent.SectorTo.Dolbeault Laurent.SectorSum.Dolbeault Laurent.SectorNew.Dolbeault
open Laurent.FiniteUniqueness.Dolbeault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def fibreScale (fibres : Finset I) (c : ℂ) (x : I → ℂ) : I → ℂ :=
  fun i => if i ∈ fibres then c * x i else x i

def inverseSectorFibreScale (fibres sector : Finset I) (c : ℂ) (x : I → ℂ) : I → ℂ :=
  fun i => if i ∈ fibres then (if i ∈ sector then c⁻¹ else c) * x i else x i

theorem fibreScale_mem (fibres punctures : Finset I) (c : ℂ) (hc : c ≠ 0)
    (x : I → ℂ) (hx : x ∈ laurentCoordinateDomain punctures) :
    fibreScale fibres c x ∈ laurentCoordinateDomain punctures := by
  apply (mem_laurentCoordinateDomain punctures _).mpr
  intro i hi
  have h := (mem_laurentCoordinateDomain punctures x).mp hx i hi
  by_cases hf : i ∈ fibres
  · simpa only [fibreScale, ite_eq_left hf] using mul_ne_zero hc h
  · simpa only [fibreScale, ite_eq_right hf] using h

theorem inverseSectorFibreScale_differentiable (fibres sector : Finset I) (c : ℂ) :
    Differentiable ℂ (inverseSectorFibreScale fibres sector c) := by
  apply differentiable_pi.mpr
  intro i
  by_cases hf : i ∈ fibres
  · simp only [inverseSectorFibreScale, ite_eq_left hf]
    exact (differentiable_apply i).const_mul _
  · simp only [inverseSectorFibreScale, ite_eq_right hf]
    exact differentiable_apply i

omit [Fintype I] in
theorem laurentInverseCoordinates_fibreScale (fibres sector : Finset I) (c : ℂ) (x : I → ℂ) :
    laurentInverseCoordinates sector (fibreScale fibres c x) =
      inverseSectorFibreScale fibres sector c (laurentInverseCoordinates sector x) := by
  funext i
  by_cases hf : i ∈ fibres <;> by_cases hs : i ∈ sector <;>
    simp [fibreScale, inverseSectorFibreScale, laurentInverseCoordinates, hf, hs, mul_comm]

private theorem equality_on_eachSector (fibres punctures : Finset I) (A : Finset I → (I → ℂ) → ℂ)
    (hA : ∀ J ∈ punctures.powerset, Differentiable ℂ (A J))
    (hz : ∀ J ∈ punctures.powerset, ∀ j ∈ J, ∀ x : I → ℂ, x j = 0 → A J x = 0)
    (c character : ℂ)
    (h : ∀ x ∈ laurentCoordinateDomain punctures,
      laurentSectorSum punctures A (fibreScale fibres c x) = character * laurentSectorSum punctures A x) :
    ∀ J ∈ punctures.powerset, ∀ x : I → ℂ, A J (inverseSectorFibreScale fibres J c x) = character * A J x := by
  have he : ∀ J ∈ punctures.powerset,
      (fun x => A J (inverseSectorFibreScale fibres J c x)) = (fun x => character * A J x) := by
    apply finiteLaurentSectors_unique punctures
      (fun J x => A J (inverseSectorFibreScale fibres J c x)) (fun J x => character * A J x)
    · intro J hJ
      exact (hA J hJ).comp (inverseSectorFibreScale_differentiable fibres J c)
    · intro J hJ
      exact (hA J hJ).const_mul character
    · intro J hJ j hj x hx
      apply hz J hJ j hj
      by_cases hf : j ∈ fibres <;> simp [inverseSectorFibreScale, hf, hx]
    · intro J hJ j hj x hx
      rw [hz J hJ j hj x hx, mul_zero]
    · intro x hx
      calc
        laurentSectorSum punctures (fun J x => A J (inverseSectorFibreScale fibres J c x)) x =
            laurentSectorSum punctures A (fibreScale fibres c x) := by
          apply Finset.sum_congr rfl
          intro J _
          rw [laurentInverseCoordinates_fibreScale]
        _ = character * laurentSectorSum punctures A x := h x hx
        _ = laurentSectorSum punctures (fun J x => character * A J x) x := Finset.mul_sum punctures.powerset _ character
  intro J hJ x
  exact congrFun (he J hJ) x

def relativeConeSections (fibres punctures : Finset I) (d : ℤ) :
    Submodule ℂ (Holomorphic.FunctionPure.holomorphicFunctions (laurentCoordinateDomain punctures)) where
  carrier := {f | ∀ c : ℂ, ∀ hc : c ≠ 0, ∀ x : laurentCoordinateDomain punctures,
    f.val ⟨fibreScale fibres c x.val, fibreScale_mem fibres punctures c hc x.val x.property⟩ = c ^ d * f.val x}
  zero_mem' := by
    intro c hc x
    exact (mul_zero (c ^ d)).symm
  add_mem' := by
    intro f g hf hg c hc x
    change f.val _ + g.val _ = c ^ d * (f.val x + g.val x)
    rw [hf c hc x, hg c hc x, mul_add]
  smul_mem' := by
    intro q f hf c hc x
    change q * f.val _ = c ^ d * (q * f.val x)
    rw [hf c hc x]
    ring

def relativeSectorSections (fibres punctures : Finset I) (d : ℤ) :
    Submodule ℂ (laurentSectorSectionFamilies punctures) where
  carrier := {A | ∀ J : Finset I, ∀ c : ℂ, c ≠ 0 → ∀ x : I → ℂ,
    laurentEntireFunction (A.val J) (inverseSectorFibreScale fibres J c x) =
      c ^ d * laurentEntireFunction (A.val J) x}
  zero_mem' := by
    intro J c hc x
    exact (mul_zero (c ^ d)).symm
  add_mem' := by
    intro A B hA hB J c hc x
    change laurentEntireFunction (A.val J) _ + laurentEntireFunction (B.val J) _ =
      c ^ d * (laurentEntireFunction (A.val J) x + laurentEntireFunction (B.val J) x)
    rw [hA J c hc x, hB J c hc x, mul_add]
  smul_mem' := by
    intro q A hA J c hc x
    change q * laurentEntireFunction (A.val J) _ = c ^ d * (q * laurentEntireFunction (A.val J) x)
    rw [hA J c hc x]
    ring

private theorem sectorOfRelative (fibres punctures : Finset I) (d : ℤ)
    (f : relativeConeSections fibres punctures d) :
    laurentSectorEquiv punctures f.val ∈ relativeSectorSections fibres punctures d := by
  let A := laurentSectorEquiv punctures f.val
  have hrec (x : I → ℂ) (hx : x ∈ laurentCoordinateDomain punctures) :
      laurentSectorSum punctures (fun J => laurentEntireFunction (A.val J)) x = f.val.val ⟨x, hx⟩ :=
    laurentSectorEquiv_reconstruct punctures f.val ⟨x, hx⟩
  intro J c hc x
  by_cases hJ : J ⊆ punctures
  · have hh : ∀ y ∈ laurentCoordinateDomain punctures,
        laurentSectorSum punctures (fun J => laurentEntireFunction (A.val J)) (fibreScale fibres c y) =
          c ^ d * laurentSectorSum punctures (fun J => laurentEntireFunction (A.val J)) y := by
      intro y hy
      rw [hrec _ (fibreScale_mem fibres punctures c hc y hy), hrec y hy]
      exact f.property c hc ⟨y, hy⟩
    exact equality_on_eachSector fibres punctures (fun J => laurentEntireFunction (A.val J))
      (fun J _ => laurentEntireFunction_differentiable (A.val J))
      (fun J _ j hj y hy => A.property.1 J j hj ⟨y, trivial⟩ hy)
      c (c ^ d) hh J (Finset.mem_powerset.mpr hJ) x
  · change laurentEntireFunction (A.val J) _ = c ^ d * laurentEntireFunction (A.val J) x
    rw [A.property.2 J hJ]
    exact (mul_zero (c ^ d)).symm

private theorem relativeOfSector (fibres punctures : Finset I) (d : ℤ)
    (A : relativeSectorSections fibres punctures d) :
    laurentSectorAssemblyMap punctures A.val ∈ relativeConeSections fibres punctures d := by
  intro c hc x
  change laurentSectorSum punctures (fun J => laurentEntireFunction (A.val.val J)) (fibreScale fibres c x.val) =
    c ^ d * laurentSectorSum punctures (fun J => laurentEntireFunction (A.val.val J)) x.val
  calc
    laurentSectorSum punctures (fun J => laurentEntireFunction (A.val.val J)) (fibreScale fibres c x.val) =
        ∑ J ∈ punctures.powerset, c ^ d * laurentEntireFunction (A.val.val J) (laurentInverseCoordinates J x.val) := by
      apply Finset.sum_congr rfl
      intro J _
      rw [laurentInverseCoordinates_fibreScale]
      exact A.property J c hc _
    _ = _ := (Finset.mul_sum punctures.powerset _ (c ^ d)).symm

/-- The actual holomorphic Laurent decomposition commutes with homogeneity
in the fibre coordinates and leaves the base coordinates unscaled. -/
def relativeLaurentSectorEquiv (fibres punctures : Finset I) (d : ℤ) :
    relativeConeSections fibres punctures d ≃ₗ[ℂ] relativeSectorSections fibres punctures d where
  toFun f := ⟨laurentSectorEquiv punctures f.val, sectorOfRelative fibres punctures d f⟩
  invFun A := ⟨laurentSectorAssemblyMap punctures A.val, relativeOfSector fibres punctures d A⟩
  map_add' f g := Subtype.ext ((laurentSectorEquiv punctures).map_add f.val g.val)
  map_smul' c f := Subtype.ext ((laurentSectorEquiv punctures).map_smul c f.val)
  left_inv f := Subtype.ext (laurentSectorAssembly_equiv punctures f.val)
  right_inv A := Subtype.ext (laurentSectorEquiv_assembly punctures A.val)

omit [Fintype I] in
private theorem fibreScale_continuous (fibres : Finset I) (x : I → ℂ) :
    Continuous (fun c : ℂ => fibreScale fibres c x) := by
  apply continuous_pi
  intro i
  by_cases hf : i ∈ fibres
  · simp only [fibreScale, ite_eq_left hf]
    exact continuous_id.mul continuous_const
  · simp only [fibreScale, ite_eq_right hf]
    exact continuous_const

/-- Negative twist degree kills the sectors having no negative fibre
coordinate, with or without punctures in the base. -/
theorem relativeSector_without_negative_fibre_zero (fibres punctures : Finset I) {d : ℤ}
    (hd : d < 0) (A : relativeSectorSections fibres punctures d)
    (J : Finset I) (hJ : Disjoint fibres J) : A.val.val J = 0 := by
  let m := d.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (ne_of_lt hd)
  have hdm : d = -(m : ℤ) := by dsimp [m]; omega
  have he (c : ℂ) (x : I → ℂ) : inverseSectorFibreScale fibres J c x = fibreScale fibres c x := by
    funext i
    by_cases hf : i ∈ fibres
    · have hj : i ∉ J := Finset.disjoint_left.mp hJ hf
      simp [inverseSectorFibreScale, fibreScale, hf, hj]
    · simp [inverseSectorFibreScale, fibreScale, hf]
  apply Subtype.ext
  funext x
  let a := laurentEntireFunction (A.val.val J)
  let u (c : ℂ) := c ^ m * a (fibreScale fibres c x.val)
  have hu : Continuous u :=
    (continuous_id.pow m).mul ((laurentEntireFunction_differentiable (A.val.val J)).continuous.comp
      (fibreScale_continuous fibres x.val))
  have key (c : ℂ) (hc : c ≠ 0) : u c = a x.val := by
    change c ^ m * a (fibreScale fibres c x.val) = a x.val
    rw [← he, show a (inverseSectorFibreScale fibres J c x.val) = c ^ d * a x.val from A.property J c hc x.val,
      hdm, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hc), one_mul]
  have hh := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hu (continuous_const (y := a x.val))
    (fun c hc => key c hc)
  have hz := congrFun hh 0
  change (0 : ℂ) ^ m * a (fibreScale fibres 0 x.val) = a x.val at hz
  change a x.val = 0
  simpa only [zero_pow (ne_of_gt hm), zero_mul] using hz.symm

#print axioms relativeLaurentSectorEquiv
#print axioms relativeSector_without_negative_fibre_zero

end

end MumfordUpstream.CubicAnalyticRelativeLaurent
