import MumfordUpstream.SingleDeshiftCohomology
import MumfordUpstream.DerivedExactCohomologyShift
import MumfordUpstream.DerivedCompositeShift

/-! Exact derived single transport agrees with shifting the ordinary
degree-zero coefficient comparison by two degrees. -/

namespace MumfordUpstream.DerivedSingleTransportDeshift

open CategoryTheory CategoryTheory.Limits
open Mumford.DeligneIntersectionComplex Mumford.SingleDegreeNormalization
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.DerivedExactCohomologyShift MumfordUpstream.DerivedSingleTransportCohomology
open MumfordUpstream.SingleDeshiftCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance (priority := 2000) : F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F

private abbrev S (V : Type*) [Category V] [Abelian V] [HasDerivedCategory V] :=
  DerivedCategory.Plus.singleFunctor V
private abbrev H (V : Type*) [Category V] [Abelian V] [HasDerivedCategory V] :=
  DerivedCategory.Plus.homologyFunctor V
private abbrev e {V : Type*} [Category V] [Abelian V] [HasDerivedCategory V] (L : V) :=
  (((DerivedCategory.Plus.singleFunctors V).shiftIso (-2 : ℤ) 2 0 (by decide)).app L).symm
private abbrev δ (V : Type*) [Category V] [Abelian V] [HasDerivedCategory V] :=
  ((H V 0).shiftIso (-2 : ℤ) 2 0 (by decide)).hom
private abbrev R := F.rightDerivedFunctorPlus
private abbrev U {V : Type*} [Category V] [Abelian V] [HasDerivedCategory V] :=
  shiftFunctor (DerivedCategory.Plus V) (-2 : ℤ)
private abbrev iso0 (L : C) := rightDerivedSingleTransport F (Iso.refl (F.obj L)) 0
private abbrev iso2 (L : C) := rightDerivedSingleTransport F (Iso.refl (F.obj L)) 2

def shiftedSingleTransportTwo (L : C) : (R F).obj ((S C 2).obj L) ≅ (S D 2).obj (F.obj L) :=
  (R F).mapIso (e L) ≪≫ ((R F).commShiftIso (-2 : ℤ)).app ((S C 0).obj L) ≪≫
    U.mapIso (iso0 F L) ≪≫ (e (F.obj L)).symm

private theorem shiftedSingleTransportTwo_homology (L : C) :
    (H D 2).map (shiftedSingleTransportTwo F L).hom ≫ (singleCohomologyIso D 2).hom.app (F.obj L) =
      (H D 2).map (iso2 F L).hom ≫ (singleCohomologyIso D 2).hom.app (F.obj L) := by
  let K := (S C 0).obj L
  let B := (S D 0).obj (F.obj L)
  let f := (e L).hom
  let g := e (F.obj L)
  let δC := (δ C).app K
  let δD := (δ D).app B
  let H₂ := H D 2
  let H₀ := H D 0
  let E₀ := (derivedExactCohomologyNatIso F 0).hom.app K
  let E₂ := (derivedExactCohomologyNatIso F 2).hom.app ((S C 2).obj L)
  let E₂' := (derivedExactCohomologyNatIso F 2).hom.app (K⟦(-2 : ℤ)⟧)
  let c₂ := (singleCohomologyIso C 2).hom.app L
  let c₀ := (singleCohomologyIso C 0).hom.app L
  let d₂ := (singleCohomologyIso D 2).hom.app (F.obj L)
  let d₀ := (singleCohomologyIso D 0).hom.app (F.obj L)
  let α := ((R F).commShiftIso (-2 : ℤ)).hom.app K
  let a := H₂.map ((R F).map f)
  let b := H₂.map α
  let v := (iso0 F L).hom
  let t := (δ D).app ((R F).obj K)
  have hc : (H C 2).map f ≫ δC ≫ c₀ = c₂ :=
    (Category.assoc _ _ _).symm.trans (derivedSingleDeshift_homology L)
  have hd : H₂.map g.hom ≫ δD ≫ d₀ = d₂ :=
    (Category.assoc _ _ _).symm.trans (derivedSingleDeshift_homology (F.obj L))
  have hg : H₂.map g.inv ≫ d₂ = δD ≫ d₀ :=
    (congrArg (H₂.map g.inv ≫ ·) hd.symm).trans ((H₂.mapIso g).inv_hom_id_assoc _)
  have hδ : H₂.map (U.map v) ≫ δD = t ≫ H₀.map v := (δ D).naturality v
  have h₀ : H₀.map v ≫ d₀ = E₀ ≫ F.map c₀ :=
    (rightDerivedSingleTransport_cohomology F (Iso.refl (F.obj L)) 0).trans
      (congrArg (E₀ ≫ ·) (Category.comp_id (F.map c₀)))
  have h₂ : H₂.map (iso2 F L).hom ≫ d₂ = E₂ ≫ F.map c₂ :=
    (rightDerivedSingleTransport_cohomology F (Iso.refl (F.obj L)) 2).trans
      (congrArg (E₂ ≫ ·) (Category.comp_id (F.map c₂)))
  have hs : b ≫ t ≫ E₀ = E₂' ≫ F.map δC :=
    derivedExactCohomologyNatIso_shiftTwo F K 2 0 (by decide)
  have hn : a ≫ E₂' = E₂ ≫ F.map ((H C 2).map f) :=
    (derivedExactCohomologyNatIso F 2).hom.naturality f
  change H₂.map ((R F).map f ≫ α ≫ U.map v ≫ g.inv) ≫ d₂ = _
  simp only [H₂.map_comp,Category.assoc]
  change a ≫ b ≫ H₂.map (U.map v) ≫ H₂.map g.inv ≫ d₂ = _
  rw [hg, reassoc_of% hδ, h₀, reassoc_of% hs, reassoc_of% hn, ← F.map_comp_assoc,
    ← F.map_comp]
  exact (congrArg (fun m => E₂ ≫ F.map m) ((Category.assoc _ _ _).trans hc)).trans h₂.symm

theorem rightDerivedSingleTransport_two_eq_shifted (L : C) :
    iso2 F L = shiftedSingleTransportTwo F L := by
  apply Iso.ext
  let K := (R F).obj ((S C 2).obj L)
  let B := (S D 2).obj (F.obj L)
  let H₂ := H D 2
  let a := (iso2 F L).hom
  let b := (shiftedSingleTransportTwo F L).hom
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  let : K.IsLE 2 := t.isLE_of_iso (iso2 F L).symm 2
  let : K.IsGE 2 := t.isGE_of_iso (iso2 F L).symm 2
  have h : H₂.map a = H₂.map b :=
    (cancel_mono ((singleCohomologyIso D 2).hom.app (F.obj L))).mp (shiftedSingleTransportTwo_homology F L).symm
  change a = b
  apply (cancel_mono (Mumford.CurveDerivedPushforward.singleDegreeIso B 2).hom).mp
  exact (singleDegreeIso_natural 2 a).trans ((congrArg (_ ≫ (S D 2).map ·) h).trans
    (singleDegreeIso_natural 2 b).symm)

#print axioms rightDerivedSingleTransport_two_eq_shifted

end
end MumfordUpstream.DerivedSingleTransportDeshift
