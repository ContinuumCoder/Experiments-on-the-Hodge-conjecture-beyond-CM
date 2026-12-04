import MumfordUpstream.CyclicPeriodNativeOverlap
import MumfordUpstream.CubicProjectiveExteriorSections
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.SectionOverlap

/-! The first eigenform as an actual global section on the cyclic period curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FormConstants
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem kaehlerChartPullback_id {S : Type} [CommRing S] [Algebra ℂ S]
    (v : Ω[S⁄ℂ]) : kaehlerChartPullback (AlgHom.id ℂ S) v = v := by
  have h : v ∈ Submodule.span S (Set.range (KaehlerDifferential.D ℂ S)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [kaehlerChartPullback_D, AlgHom.id_apply]
  | zero => simp [kaehlerChartPullback]
  | add y z hy hz hY hZ =>
    have h : kaehlerChartPullback (AlgHom.id ℂ S) (y + z) =
        kaehlerChartPullback (AlgHom.id ℂ S) y + kaehlerChartPullback (AlgHom.id ℂ S) z := by
      simp [kaehlerChartPullback]
    rw [h, hY, hZ]
  | smul a y hy hY => rw [kaehlerChartPullback_smul, hY, AlgHom.id_apply]

namespace PeriodFiniteChart

variable {b : CoverType} {p : IncidenceIndex → ℂ} {hp : Function.Injective p}
  (F : PeriodFiniteChart b p hp)

local notation "CompactCurve" => (compactPeriodCurve b p hp)

private def chartAlgebra : Bool → CommAlgCat ℂ
  | false => F.algebra
  | true => CommAlgCat.of ℂ (ReciprocalOpenRing b p)

private def chartInclusion (i : Bool) : affineComplexTest (F.chartAlgebra i) ⟶ compactPeriodOver b p hp := by
  cases i
  · exact F.inclusion
  · exact reciprocalChart

local instance chartInclusion_open (i : Bool) : IsOpenImmersion (F.chartInclusion i).left := by
  cases i
  · exact F.immersion
  · exact compactPeriodReciprocalOpen_isOpenImmersion b p hp

/-- The finite open at false and the reciprocal open at true. -/
def firstDifferentialOpen (i : Bool) : (CompactCurve).Opens :=
  (F.chartInclusion i).left.opensRange

/-- Their overlap is the intersection in the underlying compact curve. -/
theorem overlap_eq_inf : F.overlap = F.firstDifferentialOpen false ⊓ F.firstDifferentialOpen true :=
  rfl

private theorem chartOpen_affine (i : Bool) : IsAffineOpen (F.firstDifferentialOpen i) := by
  let := F.chartInclusion_open i
  let j := (F.chartInclusion i).left
  have h := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion j).mpr
    (isAffineOpen_top (Spec (.of (F.chartAlgebra i))))
  rw [Scheme.Hom.image_top_eq_opensRange] at h
  exact h

/-- The affine section ring of the actual chart range, with its complex algebra structure. -/
abbrev sectionAlgebra (i : Bool) :=
  schemeComplexPoints.affineOpenAlgebra (compactPeriodOver b p hp) (F.firstDifferentialOpen i)

/-- The canonical morphism from the spectrum of sections on a chart range. -/
def sectionInclusion (i : Bool) : affineComplexTest (F.sectionAlgebra i) ⟶ compactPeriodOver b p hp :=
  schemeComplexPoints.affineOpenSchemeMap _ _ (F.chartOpen_affine i)

private theorem sectionInclusion_range (i : Bool) :
    Set.range (F.sectionInclusion i).left = Set.range (F.chartInclusion i).left := by
  change Set.range (F.chartOpen_affine i).fromSpec = _
  rw [(F.chartOpen_affine i).range_fromSpec]
  rfl

private def sectionMap (i : Bool) : F.chartAlgebra i →ₐ[ℂ] F.sectionAlgebra i :=
  affineChartRestriction (F.chartInclusion i) (F.sectionInclusion i) (F.chartInclusion_open i)
    (le_of_eq (F.sectionInclusion_range i))

private theorem sectionMap_spec (i : Bool) :
    Spec.map (CommRingCat.ofHom (F.sectionMap i).toRingHom) ≫ (F.chartInclusion i).left =
      (F.chartOpen_affine i).fromSpec :=
  affineChartRestriction_spec _ _ _ _

/-- The chart coordinate ring is the section ring of its literal open range. -/
def sectionCoordinateEquiv (i : Bool) : F.chartAlgebra i ≃ₐ[ℂ] F.sectionAlgebra i := by
  let c := (F.chartInclusion i).left
  let j := (F.sectionInclusion i).left
  let : IsOpenImmersion c := F.chartInclusion_open i
  let : IsOpenImmersion j := (F.chartOpen_affine i).isOpenImmersion_fromSpec
  let a := Spec.map (CommRingCat.ofHom (F.sectionMap i).toRingHom)
  let g := IsOpenImmersion.lift j c (le_of_eq (F.sectionInclusion_range i).symm)
  have ha : a ≫ c = j := F.sectionMap_spec i
  have hg : g ≫ j = c := IsOpenImmersion.lift_fac j c _
  have h₁ : a ≫ g = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hg, ha, Category.id_comp]
  have h₂ : g ≫ a = 𝟙 _ := by
    apply (cancel_mono c).mp
    rw [Category.assoc, ha, hg, Category.id_comp]
  let : IsIso a := ⟨⟨g, h₁, h₂⟩⟩
  let u := CommRingCat.ofHom (F.sectionMap i).toRingHom
  let : IsIso (Scheme.Spec.map u.op) := inferInstanceAs (IsIso a)
  let : IsIso u.op := isIso_of_reflects_iso u.op Scheme.Spec
  let : IsIso u := isIso_of_op u
  exact AlgEquiv.ofBijective (F.sectionMap i) (ConcreteCategory.bijective_of_isIso u)

@[simp]
theorem sectionCoordinateEquiv_toAlgHom (i : Bool) :
    (F.sectionCoordinateEquiv i).toAlgHom = F.sectionMap i := rfl

/-- The complex algebra map from the finite affine normalization to sections on its actual chart range. -/
abbrev finiteToSection : F.algebra →ₐ[ℂ] F.sectionAlgebra false :=
  F.sectionMap false

theorem finiteToSection_spec :
    Spec.map (CommRingCat.ofHom F.finiteToSection.toRingHom) ≫ F.inclusion.left =
      (F.sectionInclusion false).left :=
  F.sectionMap_spec false

private def chartForm (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ])
    (i : Bool) : Ω[F.chartAlgebra i⁄ℂ] := by
  cases i
  · exact ω
  · exact η

private def chartOverlapMap (i : Bool) : F.chartAlgebra i →ₐ[ℂ] F.overlapAlgebra := by
  cases i
  · exact F.finiteRestriction
  · exact F.reciprocalRestriction

private theorem chartOverlapMap_spec (i : Bool) :
    Spec.map (CommRingCat.ofHom (F.chartOverlapMap i).toRingHom) ≫ (F.chartInclusion i).left =
      F.overlap_affine.fromSpec := by
  cases i
  · exact F.finiteRestriction_spec
  · exact F.reciprocalRestriction_spec

theorem overlap_le_chart (i : Bool) : F.overlap ≤ F.firstDifferentialOpen i := by
  cases i
  · exact inf_le_left
  · exact inf_le_right

/-- The section-ring restriction from one actual chart range to their intersection. -/
abbrev sectionRestriction (i : Bool) :=
  (sectionAlgebras ℂ (compactPeriodOver b p hp)).map (homOfLE (F.overlap_le_chart i)).op

private theorem sectionMap_comp (i : Bool) :
    (F.sectionRestriction i).hom.comp (F.sectionMap i) = F.chartOverlapMap i := by
  let f := (F.chartInclusion i).left
  let := F.chartInclusion_open i
  have h :
      Spec.map (CommRingCat.ofHom ((F.sectionRestriction i).hom.toRingHom.comp
        (F.sectionMap i).toRingHom)) ≫ f = F.overlap_affine.fromSpec := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, sectionMap_spec]
    exact (F.chartOpen_affine i).map_fromSpec F.overlap_affine (homOfLE (F.overlap_le_chart i)).op
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono f).mp
    (h.trans (F.chartOverlapMap_spec i).symm)))
  exact AlgHom.ext (fun x => RingHom.congr_fun he x)

/-- A regular differential over the section ring of the indicated actual chart range. -/
def localDifferentialPair (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ])
    (i : Bool) : Ω[F.sectionAlgebra i⁄ℂ] :=
  kaehlerChartPullback (F.sectionMap i) (F.chartForm ω η i)

/-- A pair of Kähler sections on the two actual chart ranges comes
from the two literal affine chart algebras. -/
theorem localDifferentialPair_surjective
    (u : Ω[F.sectionAlgebra false⁄ℂ]) (v : Ω[F.sectionAlgebra true⁄ℂ]) :
    ∃ (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]),
      F.localDifferentialPair ω η false = u ∧ F.localDifferentialPair ω η true = v := by
  let ef := F.sectionCoordinateEquiv false
  let er := F.sectionCoordinateEquiv true
  refine ⟨kaehlerChartPullback ef.symm.toAlgHom u,
    kaehlerChartPullback er.symm.toAlgHom v, ?_, ?_⟩
  · change kaehlerChartPullback ef.toAlgHom (kaehlerChartPullback ef.symm.toAlgHom u) = u
    rw [← kaehlerChartPullback_comp, AlgEquiv.comp_symm]
    exact kaehlerChartPullback_id u
  · change kaehlerChartPullback er.toAlgHom (kaehlerChartPullback er.symm.toAlgHom v) = v
    rw [← kaehlerChartPullback_comp, AlgEquiv.comp_symm]
    exact kaehlerChartPullback_id v

/-- The Kähler differentials on both chart ranges have equal images in
the section ring of their intersection. -/
theorem localDifferentialPair_agree [Fact (Irreducible (coverPolynomial b p))]
    (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ])
    (h : kaehlerChartPullback F.generic ω = kaehlerChartPullback (reciprocalOpenToField b p) η) :
    kaehlerChartPullback (F.sectionRestriction false).hom (F.localDifferentialPair ω η false) =
      kaehlerChartPullback (F.sectionRestriction true).hom (F.localDifferentialPair ω η true) := by
  simp only [localDifferentialPair, ← kaehlerChartPullback_comp, sectionMap_comp]
  exact F.differentials_agree ω η h

private def localRawForm (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]) (i : Bool) :
    (Exterior.ModuleSheaf.exteriorFormsModulePresheaf (compactPeriodOver b p hp) 1).obj
      (op (F.firstDifferentialOpen i)) := by
  change ⋀[F.sectionAlgebra i]^1 Ω[F.sectionAlgebra i⁄ℂ]
  exact exteriorPower.ιMulti (F.sectionAlgebra i) 1
    (fun _ => F.localDifferentialPair ω η i)

/-- The actual local section induced by the given finite form and the regular reciprocal form. -/
def localFormPair (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]) (i : Bool) :
    Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1,
      F.firstDifferentialOpen i) :=
  nativeExteriorSection (compactPeriodOver b p hp) 1 _ (F.localRawForm ω η i)

/-- The raw one-form on the overlap obtained from the indicated chart. -/
def overlapRawForm (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]) (i : Bool) :
    (Exterior.ModuleSheaf.exteriorFormsModulePresheaf (compactPeriodOver b p hp) 1).obj (op F.overlap) := by
  change ⋀[F.overlapAlgebra]^1 Ω[F.overlapAlgebra⁄ℂ]
  exact exteriorPower.ιMulti (F.overlapAlgebra) 1
    (fun _ => kaehlerChartPullback (F.chartOverlapMap i) (F.chartForm ω η i))

theorem localForm_restrict (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]) (i : Bool) :
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1).presheaf.map
      (homOfLE (F.overlap_le_chart i)).op (F.localFormPair ω η i) =
      nativeExteriorSection (compactPeriodOver b p hp) 1 _ (F.overlapRawForm ω η i) := by
  rw [localFormPair, nativeExteriorSection_restrict]
  congr 1
  change formsMap (F.sectionRestriction i) 1 (F.localRawForm ω η i) = _
  refine (formsMap_mk (F.sectionRestriction i) 1
    (fun _ => kaehlerChartPullback (F.sectionMap i) (F.chartForm ω η i))).trans ?_
  apply congrArg (fun v : Fin 1 → Ω[F.overlapAlgebra⁄ℂ] =>
    exteriorPower.ιMulti F.overlapAlgebra 1 v)
  funext a
  change kaehlerChartPullback (F.sectionRestriction i).hom
    (kaehlerChartPullback (F.sectionMap i) (F.chartForm ω η i)) = _
  rw [← kaehlerChartPullback_comp, sectionMap_comp]

/-- The degree-one raw form has the specified Kähler coordinate. -/
theorem localFormPair_eq_nativeExteriorSection
    (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]) (i : Bool) :
    F.localFormPair ω η i = nativeExteriorSection (compactPeriodOver b p hp) 1
      (F.firstDifferentialOpen i)
      ((exteriorPower.oneEquiv (F.sectionAlgebra i) Ω[F.sectionAlgebra i⁄ℂ]).symm
        (F.localDifferentialPair ω η i)) := by
  unfold localFormPair
  congr 1

/-- The meromorphic coordinate of the restricted raw forms is their actual
pullback along the finite and reciprocal field maps. -/
theorem overlapRawForm_finite_meromorphic [Fact (Irreducible (coverPolynomial b p))]
    (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ]) :
    (exteriorPower.oneEquiv (CurveField b p) Ω[CurveField b p⁄ℂ])
      (formsMap (CommAlgCat.ofHom F.overlapGeneric) 1 (F.overlapRawForm ω η false)) =
      kaehlerChartPullback F.generic ω := by
  rw [show formsMap (CommAlgCat.ofHom F.overlapGeneric) 1 (F.overlapRawForm ω η false) =
      exteriorPower.ιMulti (CurveField b p) 1 (fun _ => kaehlerChartPullback F.overlapGeneric
        (kaehlerChartPullback F.finiteRestriction ω)) from
    formsMap_mk (CommAlgCat.ofHom F.overlapGeneric) 1
      (fun _ => kaehlerChartPullback F.finiteRestriction ω), exteriorPower.oneEquiv_ιMulti,
    ← kaehlerChartPullback_comp, F.finiteRestriction_generic]

theorem overlapRawForms_eq_implies_meromorphic_eq [Fact (Irreducible (coverPolynomial b p))]
    (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ])
    (h : formsMap (CommAlgCat.ofHom F.overlapGeneric) 1 (F.overlapRawForm ω η false) =
      formsMap (CommAlgCat.ofHom F.overlapGeneric) 1 (F.overlapRawForm ω η true)) :
    kaehlerChartPullback F.generic ω = kaehlerChartPullback (reciprocalOpenToField b p) η := by
  have he (i : Bool) : formsMap (CommAlgCat.ofHom F.overlapGeneric) 1 (F.overlapRawForm ω η i) =
      exteriorPower.ιMulti (CurveField b p) 1 (fun _ => kaehlerChartPullback F.overlapGeneric
        (kaehlerChartPullback (F.chartOverlapMap i) (F.chartForm ω η i))) :=
    formsMap_mk (CommAlgCat.ofHom F.overlapGeneric) 1
      (fun _ => kaehlerChartPullback (F.chartOverlapMap i) (F.chartForm ω η i))
  rw [he false, he true] at h
  have h₁ := congrArg (exteriorPower.oneEquiv (CurveField b p) Ω[CurveField b p⁄ℂ]) h
  simp only [exteriorPower.oneEquiv_ιMulti] at h₁
  change kaehlerChartPullback F.overlapGeneric (kaehlerChartPullback F.finiteRestriction ω) =
    kaehlerChartPullback F.overlapGeneric (kaehlerChartPullback F.reciprocalRestriction η) at h₁
  rwa [← kaehlerChartPullback_comp, ← kaehlerChartPullback_comp,
    F.finiteRestriction_generic, F.reciprocalRestriction_generic] at h₁

private theorem chartPairOverlap_eq (i j : Bool) :
    (if i = j then F.firstDifferentialOpen i else F.overlap) =
      F.firstDifferentialOpen i ⊓ F.firstDifferentialOpen j := by
  cases i <;> cases j <;> simp [firstDifferentialOpen, chartInclusion, overlap, reciprocalChart, inf_comm]

/-- The finite and reciprocal opens cover every point of the normalization. -/
theorem firstDifferentialOpen_covers (x : CompactCurve) :
    ∃ i, x ∈ F.firstDifferentialOpen i := by
  rcases F.covers x with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- Finite and reciprocal forms with equal generic images glue as a section of the algebraic one-form sheaf. -/
theorem globalDifferentialPair_exists [Fact (Irreducible (coverPolynomial b p))]
    (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ])
    (h : kaehlerChartPullback F.generic ω = kaehlerChartPullback (reciprocalOpenToField b p) η) :
    ∃ s : Line.Bundles.structureModule CompactCurve ⟶
        Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1,
      ∀ i, s.app (F.firstDifferentialOpen i) (1 : Γ(CompactCurve, F.firstDifferentialOpen i)) =
        F.localFormPair ω η i := by
  let O (i j : Bool) := if i = j then F.firstDifferentialOpen i else F.overlap
  have hleft (i j : Bool) : O i j ≤ F.firstDifferentialOpen i :=
    (F.chartPairOverlap_eq i j).le.trans inf_le_left
  have hright (i j : Bool) : O i j ≤ F.firstDifferentialOpen j :=
    (F.chartPairOverlap_eq i j).le.trans inf_le_right
  have hForm : F.overlapRawForm ω η false = F.overlapRawForm ω η true := by
    unfold overlapRawForm
    exact congrArg (fun a : Ω[F.overlapAlgebra⁄ℂ] =>
      exteriorPower.ιMulti F.overlapAlgebra 1 (fun _ => a)) (F.differentials_agree ω η h)
  refine (SectionOverlap.Construction.SectionOverlapGluing.glue (X := CompactCurve)
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1)
    F.firstDifferentialOpen F.firstDifferentialOpen_covers O hleft hright F.chartPairOverlap_eq
    (F.localFormPair ω η) ?_).exists
  intro i j
  cases i <;> cases j
  · rfl
  · change (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1).presheaf.map
      (homOfLE (F.overlap_le_chart false)).op (F.localFormPair ω η false) =
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1).presheaf.map
      (homOfLE (F.overlap_le_chart true)).op (F.localFormPair ω η true)
    rw [localForm_restrict, localForm_restrict, hForm]
  · change (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1).presheaf.map
      (homOfLE (F.overlap_le_chart true)).op (F.localFormPair ω η true) =
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1).presheaf.map
      (homOfLE (F.overlap_le_chart false)).op (F.localFormPair ω η false)
    rw [localForm_restrict, localForm_restrict, hForm]
  · rfl

end PeriodFiniteChart

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The finite regular differential (dt/y) on the actual chart of either cover. -/
def finitePeriodFirstForm (b : CoverType) : Ω[(periodFiniteChart b p hp).algebra⁄ℂ] := by
  cases b
  · exact gaussianFiniteFirstEigenform p hp
  · exact eisensteinFiniteFirstEigenform p hp

/-- The native section-ring representatives of (dt/y) on the finite and reciprocal ranges. -/
def periodLocalFirstDifferential (b : CoverType) (i : Bool) :
    Ω[(periodFiniteChart b p hp).sectionAlgebra i⁄ℂ] :=
  (periodFiniteChart b p hp).localDifferentialPair (finitePeriodFirstForm p hp b) (reciprocalFirstEigenform b p) i

theorem periodLocalFirstDifferential_finite (b : CoverType) :
    periodLocalFirstDifferential p hp b false =
      kaehlerChartPullback (periodFiniteChart b p hp).finiteToSection (finitePeriodFirstForm p hp b) :=
  rfl

/-- Both chart representatives of (dt/y) agree under the actual restriction maps. -/
theorem periodLocalFirstDifferentials_agree (b : CoverType) :
    let F := periodFiniteChart b p hp
    kaehlerChartPullback (F.sectionRestriction false).hom (periodLocalFirstDifferential p hp b false) =
      kaehlerChartPullback (F.sectionRestriction true).hom (periodLocalFirstDifferential p hp b true) := by
  cases b
  · let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
    exact (periodFiniteChart .gaussian p hp).localDifferentialPair_agree _ _
      ((gaussianFiniteFirstEigenform_toField p hp).trans (reciprocalFirstEigenform_toField .gaussian p).symm)
  · let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
    exact (periodFiniteChart .eisenstein p hp).localDifferentialPair_agree _ _
      ((eisensteinFiniteFirstEigenform_toField p hp).trans (reciprocalFirstEigenform_toField .eisenstein p).symm)

/-- The first period differential is a genuine global algebraic one-form for either cover. -/
theorem periodGlobalFirstForm_exists (b : CoverType) :
    let F := periodFiniteChart b p hp
    let Y := compactPeriodCurve b p hp
    ∃ s : Line.Bundles.structureModule Y ⟶
        Exterior.ModuleSheaf.exteriorFormsModuleSheaf (compactPeriodOver b p hp) 1,
      ∀ i, s.app (F.firstDifferentialOpen i) (1 : Γ(Y, F.firstDifferentialOpen i)) =
        F.localFormPair (finitePeriodFirstForm p hp b) (reciprocalFirstEigenform b p) i := by
  cases b
  · let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
    exact (periodFiniteChart .gaussian p hp).globalDifferentialPair_exists _ _
      ((gaussianFiniteFirstEigenform_toField p hp).trans (reciprocalFirstEigenform_toField .gaussian p).symm)
  · let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
    exact (periodFiniteChart .eisenstein p hp).globalDifferentialPair_exists _ _
      ((eisensteinFiniteFirstEigenform_toField p hp).trans (reciprocalFirstEigenform_toField .eisenstein p).symm)

#print axioms PeriodFiniteChart.globalDifferentialPair_exists
#print axioms periodGlobalFirstForm_exists
#print axioms periodLocalFirstDifferentials_agree

end

end MumfordUpstream.CyclicPeriodCompactCurve
