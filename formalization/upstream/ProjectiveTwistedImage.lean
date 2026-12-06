import MumfordUpstream.ProjectiveTwistedExactComplex
import OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexMap

/-! The image of the twisted differential, with the inherited ordinary
differential, is an acyclic cochain complex. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open CategoryTheory
open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 2500000

variable (X : SmoothProjectivePresentation)

def twistedImage : (n : ℕ) → Submodule ℂ (X.componentForms n)
  | 0 => ⊥
  | n+1 => (componentTwistedDerivative X n).range

theorem ordinaryDerivative_mem_twistedImage (n : ℕ) (a : X.componentForms n)
    (ha : a ∈ twistedImage X n) :
    X.componentExteriorDerivative n a ∈ twistedImage X (n+1) := by
  cases n with
  | zero =>
    change a ∈ (⊥ : Submodule ℂ (X.componentForms 0)) at ha
    rw [Submodule.mem_bot] at ha
    rw [ha, map_zero]
    exact (twistedImage X 1).zero_mem
  | succ n =>
    obtain ⟨b,rfl⟩ := ha
    refine ⟨-X.componentExteriorDerivative n b, ?_⟩
    rw [map_neg, componentTwistedDerivative_exterior_anticommute, neg_neg]

def twistedImageD (n : ℕ) : twistedImage X n →ₗ[ℂ] twistedImage X (n+1) :=
  ((X.componentExteriorDerivative n).comp (twistedImage X n).subtype).codRestrict _
    (fun a => ordinaryDerivative_mem_twistedImage X n a.val a.property)

def twistedImageComplex : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℂ (twistedImage X n))
    (fun n => ModuleCat.ofHom (twistedImageD X n)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact Subtype.ext (X.componentExteriorDerivative_squared n a.val))

theorem twistedImageComplex_d (n : ℕ) :
    (twistedImageComplex X).d n (n+1) = ModuleCat.ofHom (twistedImageD X n) := by
  exact CochainComplex.of_d (fun m => ModuleCat.of ℂ (twistedImage X m))
    (fun m => ModuleCat.ofHom (twistedImageD X m)) n

section
variable
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]

theorem twistedImageD_exact (n : ℕ) (a : twistedImage X (n+1))
    (ha : twistedImageD X (n+1) a = 0) :
    ∃ b : twistedImage X n, twistedImageD X n b = a := by
  have hda : X.componentExteriorDerivative (n+1) a.val = 0 := congrArg Subtype.val ha
  obtain ⟨v,hv⟩ := a.property
  cases n with
  | zero =>
    have hV : componentTwistedDerivative X 0 v = 0 := twistedExact_ordinaryClosed_degreeOne_zero X v
      (hv.symm ▸ hda)
    exact ⟨0,Subtype.ext (by change X.componentExteriorDerivative 0 0 = a.val; rw [map_zero,← hv,hV])⟩
  | succ n =>
    obtain ⟨w,hw⟩ := twistedExact_ordinaryClosed_exists_ddc X n v (hv.symm ▸ hda)
    exact ⟨⟨componentTwistedDerivative X n w,⟨w,rfl⟩⟩,Subtype.ext (hw.trans hv)⟩
end

theorem twistedImageComplex_exactAt (n : ℕ)
    [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
    [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace] :
    (twistedImageComplex X).ExactAt n := by
  cases n with
  | zero =>
    apply HomologicalComplex.ExactAt.of_isZero
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstance : Subsingleton (↥(⊥ : Submodule ℂ (X.componentForms 0))))
  | succ n =>
    apply ((twistedImageComplex X).exactAt_iff' (i := n) (j := n+1) (k := n+1+1)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n+1))).mpr
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change ((twistedImageComplex X).d n (n+1)).hom.range =
      ((twistedImageComplex X).d (n+1) (n+1+1)).hom.ker
    rw [twistedImageComplex_d,twistedImageComplex_d]
    apply le_antisymm
    · rintro _ ⟨b,rfl⟩
      exact Subtype.ext (X.componentExteriorDerivative_squared n b.val)
    · intro a ha
      exact twistedImageD_exact X n a ha

#print axioms twistedImageD_exact
#print axioms twistedImageComplex_exactAt

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
