import CannasHarness.Chapter11HoferNativeLemma20ActualRadialSeedContinuation

/-! In the existing local affine S³ Bishop family itself, interpolate
the actual Möbius parameter from zero to the original one. There is
no zero of the true boundary trace at any interpolation stage. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 1700000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy
  Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "J₀" => (Icc (0:ℝ) 1)
local notation "ce" => Complex.equivRealProdCLM
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "ι" => nativeHoferS3PlaneProjection
local notation "ρ" => nativeBishopS3ShrinkingMobiusRadius
local notation "p" => nativeBishopS3EscapingMobiusParameter
local notation "rad" => nativeBishopS3ActualZeroParameterRadialRows
local notation "orig" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily

def nativeHoferC0MobiusContinuationClamp (s : ℝ) : ℝ := max 0 (min 1 s)

def nativeHoferS3ActualBishopMobiusPathParameter (s : ℝ) (n : ℕ) : ℝ :=
  nativeHoferC0MobiusContinuationClamp s*p n

theorem native_hofer_S3_actual_Bishop_Mobius_C0_parameter_admissible (s : ℝ) (n : ℕ) :
    |nativeHoferS3ActualBishopMobiusPathParameter s n|<1 := by
  have h0 : 0≤nativeHoferC0MobiusContinuationClamp s := le_max_left _ _
  have h1 : nativeHoferC0MobiusContinuationClamp s≤1 := max_le zero_le_one (min_le_left _ _)
  rw [nativeHoferS3ActualBishopMobiusPathParameter,abs_mul,abs_of_nonneg h0]
  exact ((mul_le_mul_of_nonneg_right h1 (abs_nonneg (p n))).trans_eq (one_mul _)).trans_lt
    (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2

def nativeHoferS3ActualBishopMobiusC0Continuation (s : ℝ) :=
  nativeBishopStandardS3MobiusFamily ρ (nativeHoferS3ActualBishopMobiusPathParameter s)
    native_bishop_S3_shrinking_mobius_radius_pos
    (fun n=>(native_bishop_S3_shrinking_mobius_radius_lt_one n).le)
    (native_hofer_S3_actual_Bishop_Mobius_C0_parameter_admissible s)

local notation "G" => nativeHoferS3ActualBishopMobiusC0Continuation
local notation "v" => nativeHoferS3ActualBishopMobiusPathParameter

theorem native_hofer_S3_actual_Bishop_Mobius_continuation_boundary_formula (n : ℕ) (s t : ℝ) :
    nativeHoferRadialActualFillingPath ((G s).filling n) 1 t=
      (ρ n:ℂ)*nativeBishopUnitMobius (v s n) ((ce).symm (nativeHoferCircle 1 t)) := by
  change (ce).symm ((ce) ((ρ n:ℂ)*nativeBishopUnitMobius (v s n) ((ce).symm (nativeHoferCircle 1 t))))=_
  rw [Complex.equivRealProdCLM.symm_apply_apply]

theorem native_hofer_S3_actual_Bishop_Mobius_continuation_endpoints_same_filling (n : ℕ) :
    (G 0).filling n=(rad).filling n ∧ (G 1).filling n=(orig).filling n := by
  change nativeBishopScaledDiskMobius (v 0 n) (ρ n)=nativeBishopScaledDiskMobius 0 (ρ n) ∧
    nativeBishopScaledDiskMobius (v 1 n) (ρ n)=nativeBishopScaledDiskMobius (p n) (ρ n)
  norm_num [nativeHoferS3ActualBishopMobiusPathParameter,nativeHoferC0MobiusContinuationClamp]

theorem native_hofer_actual_source_unit_circle_complex_norm_one (t : ℝ) :
    ‖(ce).symm (nativeHoferCircle 1 t)‖=1 := by
  rw [native_hofer_actual_round_circle_complex_phase,Complex.ofReal_one,one_mul,Complex.norm_exp_ofReal_mul_I]

theorem native_hofer_S3_actual_Bishop_Mobius_C0_boundary_radius_exact (n : ℕ) (s t : ℝ) :
    ‖nativeHoferRadialActualFillingPath ((G s).filling n) 1 t‖=ρ n := by
  have hW : ‖(ce).symm (nativeHoferCircle 1 t)‖=1 := native_hofer_actual_source_unit_circle_complex_norm_one t
  have hU := (native_bishop_mobius_closed_and_open_norm
    (native_hofer_S3_actual_Bishop_Mobius_C0_parameter_admissible s n)
    ((ce).symm (nativeHoferCircle 1 t)) hW.le).2.2 hW
  rw [native_hofer_S3_actual_Bishop_Mobius_continuation_boundary_formula,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (native_bishop_S3_shrinking_mobius_radius_pos n),hU,mul_one]

theorem native_hofer_S3_actual_Bishop_Mobius_C0_boundary_continuous_nonzero (n : ℕ) :
    Continuous (fun z : ℝ×ℝ=>nativeHoferRadialActualFillingPath ((G z.1).filling n) 1 z.2) ∧
      ∀ s t,nativeHoferRadialActualFillingPath ((G s).filling n) 1 t≠0 := by
  let w := fun t=>(ce).symm (nativeHoferCircle 1 t)
  have hW : Continuous w := (ce).symm.continuous.comp
    (native_hofer_circle_smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hNorm (t : ℝ) : ‖w t‖=1 := native_hofer_actual_source_unit_circle_complex_norm_one t
  have hV : Continuous (fun s:ℝ=>v s n) :=
    ((continuous_const.max (continuous_const.min continuous_id)).mul continuous_const)
  have hVP : Continuous (fun z:ℝ×ℝ=>((v z.1 n:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (hV.comp continuous_fst)
  have hVPW : Continuous (fun z:ℝ×ℝ=>w z.2) := hW.comp continuous_snd
  have hD : Continuous (fun z:ℝ×ℝ=>nativeCayleyDenom (v z.1 n) (w z.2)) :=
    continuous_const.sub (hVP.mul hVPW)
  have hNZ (z : ℝ×ℝ) : nativeCayleyDenom (v z.1 n) (w z.2)≠0 :=
    native_bishop_mobius_denom_nonzero_closed_disk
      (native_hofer_S3_actual_Bishop_Mobius_C0_parameter_admissible z.1 n) (hNorm z.2).le
  have hB : Continuous (fun z:ℝ×ℝ=>nativeBishopUnitMobius (v z.1 n) (w z.2)) :=
    (hVPW.sub hVP).div hD hNZ
  constructor
  · have hEq : (fun z:ℝ×ℝ=>nativeHoferRadialActualFillingPath ((G z.1).filling n) 1 z.2)=
      (fun z:ℝ×ℝ=>(ρ n:ℂ)*nativeBishopUnitMobius (v z.1 n) (w z.2)) :=
      funext (fun z=>native_hofer_S3_actual_Bishop_Mobius_continuation_boundary_formula n z.1 z.2)
    rw [hEq]
    exact continuous_const.mul hB
  · intro s t
    apply norm_ne_zero_iff.mp
    rw [native_hofer_S3_actual_Bishop_Mobius_C0_boundary_radius_exact]
    exact (native_bishop_S3_shrinking_mobius_radius_pos n).ne' 

theorem native_hofer_S3_actual_Bishop_Mobius_C0_continuation_winding_one (n : ℕ) (s : ℝ) (hs : s∈J₀) :
    nativeHoferLoopActualWinding (nativeHoferRadialActualFillingPath ((G s).filling n) 1)
      (nativeHoferRadialActualFillingPathVelocity ((G s).filling n) 1)=1 := by
  obtain ⟨hCont,hN⟩ := native_hofer_S3_actual_Bishop_Mobius_C0_boundary_continuous_nonzero n
  refine actual_native_bishop_radial_nonzero_C0_homotopy_from_seed_winding_one G n n
    (fun t _=>?_) hCont.continuousOn (fun u _ t _=>hN u t) s hs
  rw [(native_hofer_S3_actual_Bishop_Mobius_continuation_endpoints_same_filling n).1]

theorem native_hofer_S3_original_actual_escaping_Bishop_rows_have_winding_one (n : ℕ) :
    nativeHoferLoopActualWinding (nativeHoferRadialActualFillingPath ((orig).filling n) 1)
      (nativeHoferRadialActualFillingPathVelocity ((orig).filling n) 1)=1 := by
  have hW := native_hofer_S3_actual_Bishop_Mobius_C0_continuation_winding_one n 1 (right_mem_Icc.mpr zero_le_one)
  rw [(native_hofer_S3_actual_Bishop_Mobius_continuation_endpoints_same_filling n).2] at hW
  exact hW

#print axioms native_hofer_S3_actual_Bishop_Mobius_C0_parameter_admissible
#print axioms native_hofer_S3_actual_Bishop_Mobius_continuation_boundary_formula
#print axioms native_hofer_S3_actual_Bishop_Mobius_continuation_endpoints_same_filling
#print axioms native_hofer_actual_source_unit_circle_complex_norm_one
#print axioms native_hofer_S3_actual_Bishop_Mobius_C0_boundary_radius_exact
#print axioms native_hofer_S3_actual_Bishop_Mobius_C0_boundary_continuous_nonzero
#print axioms native_hofer_S3_actual_Bishop_Mobius_C0_continuation_winding_one
#print axioms native_hofer_S3_original_actual_escaping_Bishop_rows_have_winding_one
end CannasHarness.Smooth.Ch11HoferNativeBubble
