import Mumford.CubicLogResidueOverlap

/-! The exact transition maps for a principal crossing residue. -/

namespace Mumford.Cubic

open Module KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K A B ι κ : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- To represent the same fraction after restriction, rescale the new
numerator by the unit multiplying the new denominator. -/
def logNumeratorRestrictionWithUnit (q : ℕ) (t : A) (u : Bˣ) :
    logNumeratorLattice (K := K) q t →ₗ[A] logNumeratorLattice (K := K) q ((u : B) * algebraMap A B t) :=
  ((u : B) • (coefficientExteriorMap K A B q).comp (logNumeratorLattice q t).subtype).codRestrict
    ((logNumeratorLattice (K := K) q ((u : B) * algebraMap A B t)).restrictScalars A) (fun w =>
      (logNumeratorLattice_changeEquation q (algebraMap A B t) u _).mpr
        ((logNumeratorRestriction (K := K) (B := B) q t w).property))

theorem logNumeratorRestrictionWithUnit_val (q : ℕ) (t : A) (u : Bˣ)
    (w : logNumeratorLattice (K := K) q t) :
    (logNumeratorRestrictionWithUnit (K := K) q t u w).val =
      (u : B) • coefficientExteriorMap K A B q w.val := rfl

private theorem denominator_change (g t : A) (u v : Bˣ) :
    ((v*u : Bˣ) : B) * algebraMap A B (g*t) =
      ((u : B) * algebraMap A B g) * ((v : B) * algebraMap A B t) := by
  rw [Units.val_mul, map_mul]
  ac_rfl

/-- The transition on the crossing numerator module uses the product
of the units of the strict equation and the boundary equation. -/
def crossingNumeratorTransition (q : ℕ) (g t : A) (u v : Bˣ) :
    logNumeratorLattice (K := K) q (g*t) →ₗ[A]
      logNumeratorLattice (K := K) q (((u : B)*algebraMap A B g)*((v : B)*algebraMap A B t)) := by
  let h := congrArg (logNumeratorLattice (K := K) q) (denominator_change g t u v)
  let e := LinearEquiv.ofEq _ _ h
  exact (e.toLinearMap.restrictScalars A).comp (logNumeratorRestrictionWithUnit q (g*t) (v*u))

theorem crossingNumeratorTransition_val (q : ℕ) (g t : A) (u v : Bˣ)
    (w : logNumeratorLattice (K := K) q (g*t)) :
    (crossingNumeratorTransition (K := K) q g t u v w).val =
      ((v*u : Bˣ) : B) • coefficientExteriorMap K A B q w.val := by
  let h := congrArg (logNumeratorLattice (K := K) q) (denominator_change g t u v)
  exact (LinearEquiv.coe_ofEq_apply h _).trans (logNumeratorRestrictionWithUnit_val q (g*t) (v*u) w)

/-- Native residue takes the normalized numerator across an affine overlap.
The unit of the strict equation cancels and the boundary unit remains. -/
theorem crossingResidueTransition_val
    (b : Basis ι A Ω[A⁄K]) (i : ι) (d : Basis κ B Ω[B⁄K]) (j : κ) (q : ℕ)
    (g t : A) (u v : Bˣ) (hg : D K A g = b i)
    (hg' : D K B ((u : B) * algebraMap A B g) = d j)
    (ht : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hn : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (ht' : IsRegular
      (algebraMap B (hypersurfaceRing ((u : B) * algebraMap A B g)) ((v : B) * algebraMap A B t)))
    (hn' : IsRegular
      (algebraMap B (hypersurfaceRing ((v : B) * algebraMap A B t)) ((u : B) * algebraMap A B g)))
    (w : logNumeratorLattice (K := K) (q+1) (g*t)) :
    let C := hypersurfaceRing g
    let T := hypersurfaceRing ((u : B) * algebraMap A B g)
    letI := hypersurfaceOverlapAlgebra g u
    letI := hypersurfaceOverlap_tower (K := K) g u
    (crossingLogResidue d j q ((u : B) * algebraMap A B g) ((v : B)*algebraMap A B t) hg' ht' hn'
      (crossingNumeratorTransition (K := K) (q+1) g t u v w)).val =
      (v : B) • coefficientExteriorMap K C T q ((crossingLogResidue b i q g t hg ht hn w).val) := by
  let := hypersurfaceOverlapAlgebra g u
  let := hypersurfaceOverlap_tower (K := K) g u
  change hypersurfaceResidue d j q ((u : B) * algebraMap A B g)
      ((crossingNumeratorTransition (K := K) (q+1) g t u v w).val) =
    (v : B) • coefficientExteriorMap K (hypersurfaceRing g) (hypersurfaceRing ((u : B) * algebraMap A B g))
      q (hypersurfaceResidue b i q g w.val)
  rw [crossingNumeratorTransition_val]
  exact hypersurfaceResidue_restrict_changeEquations b i d j q g u v hg hg' w.val
    (mem_logNumeratorLattice_mul b (q+1) g t ht hn w.val w.property).1

#print axioms crossingResidueTransition_val

end
end Mumford.Cubic
