import CannasHarness.Chapter28ActualCornerGeneratingFunction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualCornerGradientSymmetry
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28ActualCornerGeneratingFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => (ι→ℝ)

/-- Real finite coordinate identification of covectors with gradients. -/
def finiteCovectorCoordinates : (V→L[ℝ]ℝ)→L[ℝ]V :=
  ContinuousLinearMap.pi fun i↦ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ))

theorem finiteCovectorCoordinates_pairing (L : V→L[ℝ]ℝ) (w : V) :
    cornerDot w (finiteCovectorCoordinates L)=L w := by
  have hBasis (i : ι) : w i•(Pi.single i (1:ℝ) : V)=Pi.single i (w i) := by
    rw [←Pi.single_smul,smul_eq_mul,mul_one]
  have hSum : (∑i : ι,w i•(Pi.single i (1:ℝ) : V))=w := by
    simp only [hBasis,LinearMap.sum_single_apply]
  calc
    cornerDot w (finiteCovectorCoordinates L) =
        ∑i : ι,w i*L (Pi.single i (1:ℝ)) := rfl
    _=L (∑i : ι,w i•(Pi.single i (1:ℝ):V)) := by simp only [map_sum,map_smul,smul_eq_mul]
    _=L w := congrArg L hSum

theorem cornerWithinGradient_contDiffOn (φ : V→ℝ) (D : Set V)
    (hφ : ContDiffOn ℝ ∞ φ D) (hD : UniqueDiffOn ℝ D) :
    ContDiffOn ℝ ∞ (cornerWithinGradient φ D) D := by
  have h : ContDiffOn ℝ ∞ (fderivWithin ℝ φ D) D := hφ.fderivWithin hD (by simp)
  exact (finiteCovectorCoordinates (ι:=ι)).contDiff.comp_contDiffOn h

/-- Compute the actual ordinary differential of a genuine within
gradient where the finite phase momentum point is in an open
subdomain. Its symmetry is the native true Hessian symmetry. -/
theorem cornerWithinGradient_regular_symmetry (φ : V→ℝ) (D S : Set V)
    (hφ : ContDiffOn ℝ ∞ φ D) (hS : IsOpen S) (hSD : S⊆D)
    (q : V) (hq : q∈S) (u v : V) :
    cornerDot v (fderiv ℝ (cornerWithinGradient φ D) q u)=
      cornerDot u (fderiv ℝ (cornerWithinGradient φ D) q v) := by
  let L := finiteCovectorCoordinates (ι:=ι)
  have hE : cornerWithinGradient φ D =ᶠ[𝓝 q] fun x↦L (fderiv ℝ φ x) := by
    filter_upwards [hS.mem_nhds hq] with x hx
    have hu : D∈𝓝 x := mem_of_superset (hS.mem_nhds hx) hSD
    change L (fderivWithin ℝ φ D x)=L (fderiv ℝ φ x)
    rw [fderivWithin_of_mem_nhds hu]
  have hf := (hφ.mono hSD).contDiffAt (hS.mem_nhds hq)
  have h2 : (2:ℕ∞ω)≤∞ := by
    change ((2:ℕ∞):WithTop ℕ∞)≤((⊤:ℕ∞):WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hSym := hf.isSymmSndFDerivAt (by simpa using h2)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ φ) S := (hφ.mono hSD).fderiv_of_isOpen hS (by simp)
  have hD' := ((hD.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hL := L.hasFDerivAt.comp q hD'
  have hd : fderiv ℝ (cornerWithinGradient φ D) q = L.comp (fderiv ℝ (fderiv ℝ φ) q) :=
    hE.fderiv_eq.trans hL.fderiv
  rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  change cornerDot v (finiteCovectorCoordinates (fderiv ℝ (fderiv ℝ φ) q u))=
    cornerDot u (finiteCovectorCoordinates (fderiv ℝ (fderiv ℝ φ) q v))
  rw [finiteCovectorCoordinates_pairing,finiteCovectorCoordinates_pairing]
  exact hSym.eq u v
end CannasHarness.Chapter28ActualCornerGradientSymmetry
