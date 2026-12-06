import MumfordUpstream.AlgebraicTruncationHolomorphicCoefficients
import MumfordUpstream.CartierFilteredDeRhamComparison

/-! The retained degrees of ordinary algebraic and holomorphic
truncation read as their genuine exterior coefficient sheaves. -/

namespace MumfordUpstream.AlgebraicTruncationAnalyticClass

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open MumfordUpstream.ComplexDerivedGlobalRestriction
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable (X : Over complexBase)

private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev I := Algebraic.Sheaves.algebraicDeRhamSheafComplex X
private theorem emb (q : ℕ) : E.f q = (q : ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]

def algebraicTruncationRetainedIso (r q : ℕ) (hq : r ≤ q) :
    (algebraicTruncationPlus X r).obj.X (q : ℤ) ≅ (I X).X q :=
  ((HodgeFiltration.brutal (I X) r).extendXIso E (emb q)) ≪≫
    eqToIso (by simp [HodgeFiltration.brutal,HodgeFiltration.term,hq])

theorem algebraicTruncationInclusionInt_read (r q : ℕ) (hq : r ≤ q) :
    (algebraicTruncationInclusionInt X r).f (q : ℤ) ≫
      (Analytic.De.algebraicSheafIntExtensionIso X).hom.f (q : ℤ) ≫
      ((I X).extendXIso E (emb q)).hom =
    (algebraicTruncationRetainedIso X r q hq).hom := by
  let C := I X
  let K := HodgeFiltration.brutal C r
  let β := HodgeFiltration.inclusion C r
  let a := K.extendXIso E (emb q)
  let b := C.extendXIso E (emb q)
  let e := Analytic.De.algebraicSheafIntExtensionIso X
  have hIso : e.inv.f (q : ℤ) ≫ e.hom.f (q : ℤ) = 𝟙 _ :=
    congrArg (fun v => v.f (q : ℤ)) e.inv_hom_id
  change ((extendMap β E).f (q : ℤ) ≫ e.inv.f (q : ℤ)) ≫ e.hom.f (q : ℤ) ≫ b.hom =
    (algebraicTruncationRetainedIso X r q hq).hom
  rw [Category.assoc,← Category.assoc (e.inv.f (q : ℤ)),hIso,Category.id_comp,extendMap_f β E (emb q)]
  change (a.hom ≫ β.f q ≫ b.inv) ≫ b.hom = _
  simp only [Category.assoc,b.inv_hom_id,Category.comp_id]
  have hTerm : K.X q = C.X q := by simp [K,HodgeFiltration.brutal,HodgeFiltration.term,hq]
  change a.hom ≫ β.f q = a.hom ≫ eqToHom hTerm
  congr 1
  have hq' : (r : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  simp only [β,HodgeFiltration.inclusion,HodgeFiltration.inclusionTerm,hq',dite_eq_left]

#print axioms algebraicTruncationInclusionInt_read

variable [IsIntegral X.left] [Smooth X.hom]

private abbrev H := Algebraic.HolomorphicSheafMap.analyticHolomorphicSheafComplex X
private abbrev P := direct (Analytification.Base.analytificationMap X)

def nativeHolomorphicDegreeRead (q : ℕ) :
    (nativeHolomorphicPlus X).obj.X (q : ℤ) ≅ (H X).X q :=
  (H X).extendXIso E (emb q)

theorem algebraicTruncationHolomorphicDirectMap_term_read (r q : ℕ) (hq : r ≤ q) :
    (algebraicTruncationHolomorphicDirectMap X r).hom.f (q : ℤ) ≫ (P X).map (nativeHolomorphicDegreeRead X q).hom =
    (algebraicTruncationRetainedIso X r q hq).hom ≫
      (Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap X).f q := by
  let A := Analytic.De.algebraicSheafIntExtensionIso X
  let J := Algebraic.HolomorphicSheafMap.algebraicToHolomorphicSheafMap X
  let K := Complex.Extension.mapExtendIso (P X) E (H X)
  let t := ((I X).extendXIso E (emb q))
  let r' := nativeHolomorphicDegreeRead X q
  let y := (((P X).mapHomologicalComplex (.up ℕ)).obj (H X)).extendXIso E (emb q)
  have hK : K.hom.f (q : ℤ) ≫ y.hom = (P X).map r'.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f (P X) E (H X) (emb q)
  have hInv : K.inv.f (q : ℤ) ≫ (P X).map r'.hom = y.hom := by
    have h := congrArg (fun f => f.f (q : ℤ)) K.inv_hom_id
    rw [← hK,← Category.assoc]
    exact (congrArg (· ≫ y.hom) h).trans (Category.id_comp _)
  rw [algebraicTruncationHolomorphicDirectMap_underlying]
  change ((algebraicTruncationInclusionInt X r).f (q : ℤ) ≫
    (A.hom.f (q : ℤ) ≫ (extendMap J E).f (q : ℤ) ≫ K.inv.f (q : ℤ))) ≫
      (P X).map r'.hom = _
  simp only [Category.assoc]
  rw [hInv,extendMap_f J E (emb q)]
  change (algebraicTruncationInclusionInt X r).f (q : ℤ) ≫ A.hom.f (q : ℤ) ≫
    (t.hom ≫ J.f q ≫ y.inv) ≫ y.hom = _
  simp only [Category.assoc,y.inv_hom_id]
  rw [← Category.assoc (A.hom.f (q : ℤ)),← Category.assoc ((algebraicTruncationInclusionInt X r).f (q : ℤ)),
    algebraicTruncationInclusionInt_read X r q hq]
  exact congrArg ((algebraicTruncationRetainedIso X r q hq).hom ≫ ·) (Category.comp_id (J.f q))

#print axioms algebraicTruncationHolomorphicDirectMap_term_read

end
end MumfordUpstream.AlgebraicTruncationAnalyticClass
