import MumfordUpstream.GaussianCofiniteProjectiveFibres
import MumfordUpstream.GaussianTateHilbertMultisections
import MumfordUpstream.GaussianCompactFibrePointSign
import MumfordUpstream.ProjectiveFibreInvolution

/-! The marked open and the covering sign of the concrete smooth
fourfold used by the Hilbert-scheme argument. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (c : ℂ)
variable (r : RootParameterCharacter) (hr : rootOriginalCharacter r puncturedParameterCoordinate = c)

private abbrev s := finiteParameterPoint c
private abbrev U := actualComplexFibre (Y.openChart ≫ Y.parameter) (s c)
private abbrev v := complexFibreMap Y.parameter (s c) Y.openChart
private abbrev F := actualComplexFibre Y.parameter (s c)
private abbrev α := gaussianWeierstrassOddOpen p

private def eO : originalGaussianFibreOver p r ≅ U Y c :=
  Over.isoMk (gaussianOriginalMarkedFibreIso Y c r hr) (gaussianOriginalMarkedFibreIso_structure Y c r hr)

private def eF (M : GaussianSmoothFibre Y c) : M.F.toOver ≅ F Y c :=
  Over.isoMk M.iso M.above

private abbrev d := complexFibreEnd Y.parameter (s c) Y.sign Y.signParameter

private theorem openSign_over : α ≫ Y.openChart ≫ Y.parameter = Y.openChart ≫ Y.parameter := by
  have h : Y.sign ≫ Y.parameter = Y.parameter := Y.signParameter
  rw [← Category.assoc α Y.openChart,← Y.chartSign,Category.assoc,h]

private abbrev u := complexFibreEnd (Y.openChart ≫ Y.parameter) (s c) α (openSign_over Y)

private theorem originalMarkedIso_sign :
    originalGaussianFibreSignOver p r ≫ (eO Y c r hr).hom = (eO Y c r hr).hom ≫ u Y c := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · let e := (gaussianOriginalMarkedFibreIso Y c r hr).hom
    let pr := pullback.fst (Y.openChart ≫ Y.parameter).left (s c).left
    change (originalGaussianFibreSign p r ≫ e) ≫ pr = (e ≫ (u Y c).left) ≫ pr
    have hEnd : (u Y c).left ≫ pr = pr ≫ (α (p := p)).left :=
      complexFibreEnd_fst _ _ _ (openSign_over Y)
    have hIso : e ≫ pr = pullback.fst _ _ := gaussianOriginalMarkedFibreIso_fst Y c r hr
    rw [Category.assoc,Category.assoc,hEnd,hIso,← Category.assoc e,hIso,originalGaussianFibreSign_fst]
  · let e := (gaussianOriginalMarkedFibreIso Y c r hr).hom
    let pr := pullback.snd (Y.openChart ≫ Y.parameter).left (s c).left
    change (originalGaussianFibreSign p r ≫ e) ≫ pr = (e ≫ (u Y c).left) ≫ pr
    have hEnd : (u Y c).left ≫ pr = pr := complexFibreEnd_snd _ _ _ (openSign_over Y)
    have hIso : e ≫ pr = pullback.snd _ _ := gaussianOriginalMarkedFibreIso_structure Y c r hr
    rw [Category.assoc,Category.assoc,hEnd,hIso,originalGaussianFibreSign_snd]

/-- The original normalized open immersed in the chosen smooth projective
model of the same scheme-theoretic fibre. -/
def gaussianSmoothFibreOpen (M : GaussianSmoothFibre Y c) : U Y c ⟶ M.F.toOver :=
  v Y c ≫ (eF Y c M).inv

def gaussianOriginalToMarkedFibre : originalGaussianFibreOver p r ≅ U Y c :=
  eO Y c r hr

def gaussianOriginalFibreToSmooth (M : GaussianSmoothFibre Y c) : originalGaussianFibreOver p r ⟶ M.F.toOver :=
  (gaussianOriginalToMarkedFibre Y c r hr).hom ≫ gaussianSmoothFibreOpen Y c M

instance (M : GaussianSmoothFibre Y c) : IsOpenImmersion (gaussianOriginalFibreToSmooth Y c r hr M).left := by
  let : IsIso (eO Y c r hr).hom.left := inferInstanceAs (IsIso ((Over.forget _).map (eO Y c r hr).hom))
  let : IsIso (eF Y c M).inv.left := inferInstanceAs (IsIso ((Over.forget _).map (eF Y c M).inv))
  let : IsOpenImmersion (v Y c).left := complexFibreMap_isOpenImmersion Y.parameter (s c) Y.openChart Y.chartOpen
  change IsOpenImmersion ((eO Y c r hr).hom.left ≫ (v Y c).left ≫ (eF Y c M).inv.left)
  infer_instance

def gaussianSmoothFibreSign (M : GaussianSmoothFibre Y c) : M.F.toOver ⟶ M.F.toOver :=
  (eF Y c M).hom ≫ d Y c ≫ (eF Y c M).inv

theorem gaussianSmoothFibreSign_sq (M : GaussianSmoothFibre Y c) :
    gaussianSmoothFibreSign Y c M ≫ gaussianSmoothFibreSign Y c M = 𝟙 _ := by
  simp only [gaussianSmoothFibreSign,Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc (d Y c),complexFibreEnd_sq _ _ _ _ Y.signSquare,Category.id_comp,Iso.hom_inv_id]

theorem gaussianOriginalFibreToSmooth_sign (M : GaussianSmoothFibre Y c) :
    originalGaussianFibreSignOver p r ≫ gaussianOriginalFibreToSmooth Y c r hr M =
      gaussianOriginalFibreToSmooth Y c r hr M ≫ gaussianSmoothFibreSign Y c M := by
  have hC : u Y c ≫ v Y c = v Y c ≫ d Y c :=
    complexFibreMap_equivariant Y.parameter (s c) Y.openChart Y.sign α Y.signParameter Y.chartSign.symm
  simp only [gaussianOriginalFibreToSmooth,gaussianOriginalToMarkedFibre,gaussianSmoothFibreOpen,
    gaussianSmoothFibreSign,Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc (originalGaussianFibreSignOver p r),originalMarkedIso_sign,Category.assoc,
    ← Category.assoc (u Y c),hC,Category.assoc]

#print axioms gaussianOriginalFibreToSmooth_sign
#print axioms gaussianSmoothFibreSign_sq

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
