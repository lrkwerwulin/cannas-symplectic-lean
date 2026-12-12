import CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
namespace CannasHarness.Chapter29ActualBoundaryPivotGauge
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice

/-- A genuine phase sending a nonzero complex value to its positive
radius,computed without an angular branch or a logarithm. -/
def actualPositiveRadiusPhase (z : ℂ) (hz : z≠0) : Circle :=
  ⟨(‖z‖ : ℂ)/z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)])⟩

theorem actualPositiveRadiusPhase_mul (z : ℂ) (hz : z≠0) :
    (actualPositiveRadiusPhase z hz : ℂ)*z=(‖z‖ : ℂ) :=
  div_mul_cancel₀ _ hz

theorem actualPositiveRadiusPhase_of_positive (r : ℝ) (hr : 0<r) :
    actualPositiveRadiusPhase (r : ℂ) (by exact_mod_cast hr.ne')=1 := by
  apply Circle.coe_injective
  change (‖(r : ℂ)‖ : ℂ)/(r : ℂ)=1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_self (by exact_mod_cast hr.ne')]

theorem actualPositiveRadiusPhase_continuous :
    Continuous (fun z : {z : ℂ // z≠0}↦actualPositiveRadiusPhase z.val z.property) := by
  apply Continuous.subtype_mk
  exact (Complex.ofRealCLM.continuous.comp continuous_subtype_val.norm).div
    continuous_subtype_val (fun z↦z.property)

variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "TD" => (S.indices→Circle)
local notation "OrigN" => (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker
local notation "rot" => actualKernelZeroRotation Gamma normal bounds S.indices

/-- The literal original open level-patch:precisely the nonpivot
coordinate entries are required to be nonzero. -/
def actualBoundaryLevelWindow : Set Z := {z | ∀i : NN,z.val i.val≠0}
local notation "U" => actualBoundaryLevelWindow Gamma normal bounds P S B

theorem actualBoundaryLevelWindow_open : IsOpen U := by
  have he : U=⋂i : NN,{z : Z | z.val i.val≠0} := by
    ext z
    simp [actualBoundaryLevelWindow]
  rw [he]
  exact isOpen_iInter_of_finite (fun i↦isOpen_ne.preimage ((continuous_apply i.val).comp continuous_subtype_val))

theorem actualBoundaryLevelWindow_rotation (g : TD) (z : U) : rot g z.val∈U := by
  intro i
  exact mul_ne_zero (Circle.coe_ne_zero (g i.val)) (z.property i)

/-- The actual lift of the original kernel rotation to the same open
input,with precisely the original action on the underlying level. -/
def actualBoundaryLevelWindowRotate (g : OrigN) (z : U) : U :=
  ⟨rot g.val z.val,actualBoundaryLevelWindow_rotation Gamma normal bounds P S B g.val z⟩
local notation "move" => actualBoundaryLevelWindowRotate Gamma normal bounds Z0 P S B
local notation "K" => actualBoundaryPivotKernelHomeomorph Gamma normal bounds Z0 P S B

/-- Actual unique WHOLE-kernel element putting every nonpivot
coordinate on the positive real radius. -/
def actualBoundaryPositiveGauge (z : U) : OrigN :=
  (K).symm (fun i : NN↦actualPositiveRadiusPhase (z.val.val i.val) (z.property i))
local notation "gg" => actualBoundaryPositiveGauge Gamma normal bounds Z0 P S B

theorem actualBoundaryPositiveGauge_continuous : Continuous gg := by
  apply (K).symm.continuous_toFun.comp
  apply continuous_pi
  intro i
  let f : U→{a : ℂ // a≠0} := fun z↦⟨z.val.val i.val,z.property i⟩
  have hf : Continuous f := ((continuous_apply i.val).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  exact actualPositiveRadiusPhase_continuous.comp hf

theorem actualBoundaryPositiveGauge_nonpivot (z : U) (i : NN) :
    (gg z).val i.val=actualPositiveRadiusPhase (z.val.val i.val) (z.property i) :=
  actualBoundaryPivotKernelHomeomorph_inverse_nonpivot Gamma normal bounds Z0 P S B _ i

/-- The actual ORIGINAL level point produced by gauge fixing. -/
def actualBoundaryNormalizedLevelPoint (z : U) : Z := rot (gg z).val z.val
local notation "normZ" => actualBoundaryNormalizedLevelPoint Gamma normal bounds Z0 P S B

theorem actualBoundaryNormalizedLevelPoint_nonpivot (z : U) (i : NN) :
    (normZ z).val i.val=(‖z.val.val i.val‖ : ℂ) := by
  change ((gg z).val i.val : ℂ)*z.val.val i.val=_
  rw [actualBoundaryPositiveGauge_nonpivot]
  exact actualPositiveRadiusPhase_mul _ _

theorem actualBoundaryPositiveGauge_mul_on_orbit (g : OrigN) (z : U) :
    gg (move g z)*g=gg z := by
  apply (K).injective
  rw [map_mul]
  funext i
  change K (gg (move g z)) i*K g i=K (gg z) i
  simp only [actualBoundaryPivotKernelHomeomorph_value]
  apply Circle.coe_injective
  rw [Circle.coe_mul]
  apply mul_right_cancel₀ (z.property i)
  rw [mul_assoc]
  change ((gg (move g z)).val i.val : ℂ)*(move g z).val.val i.val=
    ((gg z).val i.val : ℂ)*z.val.val i.val
  have hy := actualBoundaryNormalizedLevelPoint_nonpivot Gamma normal bounds Z0 P S B (move g z) i
  have hz := actualBoundaryNormalizedLevelPoint_nonpivot Gamma normal bounds Z0 P S B z i
  change (((gg (move g z)).val i.val : ℂ)*(move g z).val.val i.val)=_ at hy
  change (((gg z).val i.val : ℂ)*z.val.val i.val)=_ at hz
  rw [hy,hz]
  change (‖(g.val i.val : ℂ)*z.val.val i.val‖ : ℂ)=(‖z.val.val i.val‖ : ℂ)
  rw [norm_mul,Circle.norm_coe,one_mul]

/-- Gauge-fixed representatives really agree along every original N
orbit,not just on a chosen smooth section of the projection. -/
theorem actualBoundaryNormalizedLevelPoint_orbit_invariant (g : OrigN) (z : U) :
    normZ (move g z)=normZ z := by
  change rot (gg (move g z)).val (rot g.val z.val)=rot (gg z).val z.val
  rw [←actualKernelZeroRotation_mul]
  exact congrArg (fun h : OrigN↦rot h.val z.val)
    (actualBoundaryPositiveGauge_mul_on_orbit Gamma normal bounds Z0 P S B g z)

variable [FiniteDimensional ℝ D]
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B
local notation "M" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B
local notation "secZ" => actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B

/-- A positive real slice point is already normalized by the literal
phase formula,including its actual WHOLE-kernel representative. -/
theorem actualBoundaryPivotZeroSection_mem_levelWindow (w : W) : secZ w∈U := by
  intro i hz
  have hp := (actualBoundaryPivotFill_nonpivot_positive Gamma normal bounds Z0 R0 h0 P S B w.val w.property i).1
  change 0<((secZ w).val i.val).re at hp
  rw [hz,Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

theorem actualBoundaryPositiveGauge_on_slice (w : W) :
    gg ⟨secZ w,actualBoundaryPivotZeroSection_mem_levelWindow Gamma normal bounds Z0 R0 h0 P S B w⟩=1 := by
  apply (K).injective
  rw [map_one]
  funext i
  rw [actualBoundaryPivotKernelHomeomorph_value,actualBoundaryPositiveGauge_nonpivot]
  have hp := actualBoundaryPivotFill_nonpivot_positive Gamma normal bounds Z0 R0 h0 P S B w.val w.property i
  have hh : (secZ w).val i.val=(((secZ w).val i.val).re : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact hp.2
  apply Circle.coe_injective
  change (‖(secZ w).val i.val‖ : ℂ)/(secZ w).val i.val=1
  have hPos : 0<((secZ w).val i.val).re := hp.1
  rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPos,div_self (by exact_mod_cast hPos.ne')]

end CannasHarness.Chapter29ActualBoundaryPivotGauge
