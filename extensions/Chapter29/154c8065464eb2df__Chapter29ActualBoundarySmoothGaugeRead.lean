import CannasHarness.Chapter29ActualBoundaryPivotMarking
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology ComplexConjugate
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotGauge
open CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
open CannasHarness.Chapter29ActualBoundaryPivotMarking

/-- Both positive and negative integer powers on the unit Circle are
actual real-smooth polynomials in z and its conjugate. Outside the
circle we use the polynomial extension, not a false inverse formula. -/
def signedPhasePolynomial : ℤ→ℂ→ℂ
  | .ofNat a => fun z↦z^a
  | .negSucc a => fun z↦(conj z)^(a+1)

theorem signedPhasePolynomial_contDiff (a : ℤ) : ContDiff ℝ ∞ (signedPhasePolynomial a) := by
  cases a with
  | ofNat k => exact contDiff_id.pow k
  | negSucc k => exact Complex.conjCLE.contDiff.pow (k+1)

theorem signedPhasePolynomial_circle (a : ℤ) (t : Circle) :
    signedPhasePolynomial a (t : ℂ)=((t^a : Circle) : ℂ) := by
  cases a with
  | ofNat k => rfl
  | negSucc k =>
    simp only [signedPhasePolynomial,zpow_negSucc,Circle.coe_inv_eq_conj,Circle.coe_pow,map_pow]

/-- The original normalizing scalar without membership evidence. -/
def ambientPositivePhase (z : ℂ) : ℂ := (‖z‖ : ℂ)/z

theorem ambientPositivePhase_contDiffAt (z : ℂ) (hz : z≠0) : ContDiffAt ℝ ∞ ambientPositivePhase z := by
  rw [show ambientPositivePhase=(fun w : ℂ↦(‖w‖ : ℂ)*w⁻¹) from
    funext (fun w↦div_eq_mul_inv _ _)]
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ↦(‖w‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)
  exact hn.mul (contDiffAt_inv ℝ hz)

variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "E" => actualPivotIndexEquiv B.pivot.index
local notation "X0" => Fin n→ℂ
local notation "A0" => S.indices→ℂ
local notation "U" => actualBoundaryLevelWindow Gamma normal bounds P S B
local notation "gg" => actualBoundaryPositiveGauge Gamma normal bounds Z0 P S B
local notation "A" => actualSelectedNormalCoordinates Gamma normal B.pivot.basis S.indices
local notation "pr" => actualBoundaryPivotTorusProjection Gamma normal bounds P S B

def actualBoundaryAmbientNonzeroWindow : Set A0 := {z | ∀i : NN,z i.val≠0}
local notation "O" => actualBoundaryAmbientNonzeroWindow Gamma normal bounds P S B

theorem actualBoundaryAmbientNonzeroWindow_open : IsOpen O := by
  have he : O=⋂i : NN,{z : A0 | z i.val≠0} := by ext z; simp [actualBoundaryAmbientNonzeroWindow]
  rw [he]
  exact isOpen_iInter_of_finite (fun i↦isOpen_ne_fun (continuous_apply i.val : Continuous (fun z : A0↦z i.val)) continuous_const)

/-- Ambient formula for the pivot readout: the actual kernel pivot
phases are the inverse product of the actual nonpivot phases with
the checked local signed integer exponents. No choice of angles. -/
def actualBoundaryAmbientGaugeRead (z : A0) : X0 := by
  classical
  letI : Fintype NN := Fintype.ofFinite _
  exact fun k↦conj (∏i : NN,signedPhasePolynomial (A i.val k) (ambientPositivePhase (z i.val)))*
    z (B.pivot.index k)
local notation "f" => actualBoundaryAmbientGaugeRead Gamma normal bounds P S B

theorem actualBoundaryAmbientGaugeRead_contDiffOn : ContDiffOn ℝ ∞ f O := by
  classical
  letI : Fintype NN := Fintype.ofFinite _
  apply contDiffOn_pi.mpr
  intro k
  have h (i : NN) : ContDiffOn ℝ ∞ (fun z : A0↦ambientPositivePhase (z i.val)) O := by
    intro z hz
    exact ((ambientPositivePhase_contDiffAt (z i.val) (hz i)).comp z
      (contDiff_apply ℝ ℂ i.val).contDiffAt).contDiffWithinAt
  have hP : ContDiffOn ℝ ∞ (fun z : A0↦∏i : NN,signedPhasePolynomial (A i.val k) (ambientPositivePhase (z i.val))) O :=
    contDiffOn_prod (fun i _↦(signedPhasePolynomial_contDiff (A i.val k)).comp_contDiffOn (h i))
  exact (Complex.conjCLE.contDiff.comp_contDiffOn hP).mul ((contDiff_apply ℝ ℂ (B.pivot.index k)).contDiffOn)

variable [FiniteDimensional ℝ D]
local notation "readW" => actualBoundaryPivotGaugeRead Gamma normal bounds Z0 R0 h0 P S B
theorem actualBoundaryPivotGaugeRead_ambient (z : U) : (readW z).val=f z.val.val := by
  classical
  letI : Fintype NN := Fintype.ofFinite _
  funext k
  have hK : pr (gg z).val=1 := by
    have hm : (gg z).val∈(pr).ker := (actualBoundaryPivotTorusProjection_kernel Gamma normal bounds Z0 P S B).symm ▸ (gg z).property
    exact hm
  have hp := congr_fun hK k
  change literalIntegerTorusMap A (gg z).val k=1 at hp
  rw [pivotTorusMap_factor A E (actualBoundaryPivot_matrix_value Gamma normal bounds P S B)] at hp
  simp only [actualPivotIndexEquiv_pivot,actualPivotIndexEquiv_free] at hp
  let gprod : Circle := ∏i : NN,(gg z).val i.val^(A i.val k)
  have hh : (gg z).val (B.pivot.index k)=gprod⁻¹ := calc
    _=((gg z).val (B.pivot.index k)*gprod)*gprod⁻¹ := by simp [mul_assoc]
    _=gprod⁻¹ := by rw [show (gg z).val (B.pivot.index k)*gprod=1 from hp,one_mul]
  have hC : Circle.coeHom gprod=∏i : NN,signedPhasePolynomial (A i.val k) (ambientPositivePhase (z.val.val i.val)) := by
    rw [show gprod=∏i : NN,(gg z).val i.val^(A i.val k) from rfl,map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change (((gg z).val i.val^(A i.val k) : Circle) : ℂ)=_
    rw [←signedPhasePolynomial_circle,actualBoundaryPositiveGauge_nonpivot]
    rfl
  change ((gg z).val (B.pivot.index k) : ℂ)*z.val.val (B.pivot.index k)=f z.val.val k
  rw [hh,Circle.coe_inv_eq_conj]
  exact congrArg (fun c : ℂ↦conj c*z.val.val (B.pivot.index k)) hC
end CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
