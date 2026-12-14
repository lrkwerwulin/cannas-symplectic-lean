import CannasHarness.Chapter11HoferNativeBishopS3ActualThreeMarks

/-! The repair is an actual source reparametrization of the very same
disk: inverse chart change, actual radial markers, and identical lifted
images, including the true boundary and the open disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Complex Set Function
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "p" => nativeBishopS3EscapingMobiusParameter
local notation "B" => nativeBishopUnitMobius
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "D" => nativeHoferRoundDisk 1
local notation "S" => nativeRoundBoundary 1

def nativeBishopS3ActualZeroParameterRadialRows :=
  nativeBishopStandardS3MobiusFamily e (fun _=>0) native_bishop_S3_shrinking_mobius_radius_pos
    (fun n=>(native_bishop_S3_shrinking_mobius_radius_lt_one n).le) (fun _=>by norm_num)

def nativeBishopS3ActualMobiusSourceUndo (n : ℕ) : P→P :=
  nativeBishopScaledDiskMobius (-(p n)) 1

local notation "G" => nativeBishopS3ActualZeroParameterRadialRows
local notation "undo" => nativeBishopS3ActualMobiusSourceUndo

theorem native_bishop_S3_radial_rows_literal_filling (n : ℕ) (z : P) :
    (G).filling n z=CE (((e n:ℝ):ℂ)*(CE).symm z) := by
  change CE (((e n:ℝ):ℂ)*B 0 ((CE).symm z))=_
  simp only [nativeBishopUnitMobius,nativeCayleyDenom,Complex.ofReal_zero,sub_zero,zero_mul,div_one]

theorem native_bishop_S3_actual_mobius_undo_then_filling_eq_same_original_radial_row
    (n : ℕ) {z : P} (hz : z∈K) :
    (F).filling n (undo n z)=(G).filling n z := by
  let w := (CE).symm z
  have hw : ‖w‖≤1 := by
    change nativeHoferRadiusSq z≤(1:ℝ)^2 at hz
    rw [native_round_radius_sq_of_prod] at hz
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hz
  have hp : |-(p n)|<1 := by
    rw [abs_neg]
    exact (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2
  have hi : B (p n) (B (-(p n)) w)=w := by
    simpa only [neg_neg] using native_bishop_mobius_true_inverse hp w hw
  rw [native_bishop_S3_radial_rows_literal_filling]
  change CE (((e n:ℝ):ℂ)*B (p n) ((CE).symm (CE ((1:ℂ)*B (-(p n)) w))))=_
  rw [Complex.equivRealProdCLM.symm_apply_apply,one_mul,hi]

theorem native_bishop_S3_actual_undo_bijective_on_each_literal_disk_domain (n : ℕ) :
    BijOn (undo n) K K ∧ BijOn (undo n) D D ∧ BijOn (undo n) S S := by
  let move := nativeBishopScaledDiskMobius (p n) 1
  have hp := (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2
  have hm := native_bishop_scaled_mobius_true_closed_and_circle hp zero_lt_one
  have hu : |-(p n)|<1 := by simpa only [abs_neg] using hp
  have heu := native_bishop_scaled_mobius_true_closed_and_circle hu zero_lt_one
  have hI : ∀ z∈K, undo n (move z)=z := by
    intro z hz
    let w := (CE).symm z
    have hw : ‖w‖≤1 := by
      change nativeHoferRadiusSq z≤(1:ℝ)^2 at hz
      rw [native_round_radius_sq_of_prod] at hz
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hz
    have h := native_bishop_mobius_true_inverse hp w hw
    change CE ((1:ℂ)*B (-(p n)) ((CE).symm (CE ((1:ℂ)*B (p n) w))))=z
    rw [Complex.equivRealProdCLM.symm_apply_apply,one_mul,one_mul,h]
    exact Complex.equivRealProdCLM.apply_symm_apply z
  have hBij (T : Set P) (hTK : T⊆K) (hmap : MapsTo (undo n) T T)
      (hf : MapsTo move T T) : BijOn (undo n) T T := by
    refine ⟨hmap,heu.2.2.2.mono hTK,?_⟩
    intro z hz
    exact ⟨move z,hf hz,hI z (hTK hz)⟩
  have hSK : S⊆K := fun _ hz=>(show nativeHoferRadiusSq _=(1:ℝ)^2 from hz).le
  exact ⟨hBij K Subset.rfl heu.1 hm.1,
    hBij D (native_hofer_round_disk_subset_closed 1) heu.2.1 hm.2.1,
    hBij S hSK heu.2.2.1 hm.2.2.1⟩

theorem native_bishop_S3_actual_unparametrized_lifted_open_closed_and_boundary_images_unchanged
    (n : ℕ) :
    ((fun z=>((F).height n z,(F).projection n z)) '' K) = (fun z=>((G).height n z,(G).projection n z)) '' K ∧
    ((fun z=>((F).height n z,(F).projection n z)) '' D) = (fun z=>((G).height n z,(G).projection n z)) '' D ∧
    ((fun z=>((F).height n z,(F).projection n z)) '' S) = (fun z=>((G).height n z,(G).projection n z)) '' S := by
  let f := fun z : P=>((F).height n z,(F).projection n z)
  let g := fun z : P=>((G).height n z,(G).projection n z)
  let L := fun w : P=>(nativeHoferS3PlaneHeight w-nativeBishopS3UnitBoundaryTranslation (e n),
    nativeHoferS3PlaneProjection w)
  have h (z : P) (hz : z∈K) : f (undo n z)=g z := by
    change L ((F).filling n (undo n z))=L ((G).filling n z)
    rw [native_bishop_S3_actual_mobius_undo_then_filling_eq_same_original_radial_row n hz]
  have hb := native_bishop_S3_actual_undo_bijective_on_each_literal_disk_domain n
  have hImg (T : Set P) (hTK : T⊆K) (hB : BijOn (undo n) T T) : f '' T=g '' T := by
    ext u
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨w,hw,he⟩ := hB.2.2 hz
      exact ⟨w,hw,(h w (hTK hw)).symm.trans (congrArg f he)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨undo n z,hB.1 hz,h z (hTK hz)⟩
  have hSK : S⊆K := fun _ hz=>(show nativeHoferRadiusSq _=(1:ℝ)^2 from hz).le
  exact ⟨hImg K Subset.rfl hb.1,hImg D (native_hofer_round_disk_subset_closed 1) hb.2.1,hImg S hSK hb.2.2⟩

theorem native_bishop_S3_actual_undo_preserves_true_radial_boundary_assignments
    (n : ℕ) {w : ℂ} (hw : ‖w‖=1) :
    undo n (CE w)∈S ∧
    (F).projection n (undo n (CE w))=nativeHoferS3PlaneProjection (CE (((e n:ℝ):ℂ)*w)) := by
  have hz : CE w∈S := native_bishop_S3_actual_mark_source_is_boundary hw
  have hK : CE w∈K := (show nativeHoferRadiusSq (CE w)=(1:ℝ)^2 from hz).le
  refine ⟨(native_bishop_S3_actual_undo_bijective_on_each_literal_disk_domain n).2.2.1 hz,?_⟩
  change nativeHoferS3PlaneProjection ((F).filling n (undo n (CE w)))=_
  rw [native_bishop_S3_actual_mobius_undo_then_filling_eq_same_original_radial_row n hK,
    native_bishop_S3_radial_rows_literal_filling,Complex.equivRealProdCLM.symm_apply_apply]

#print axioms native_bishop_S3_actual_mobius_undo_then_filling_eq_same_original_radial_row
#print axioms native_bishop_S3_actual_undo_bijective_on_each_literal_disk_domain
#print axioms native_bishop_S3_actual_unparametrized_lifted_open_closed_and_boundary_images_unchanged
#print axioms native_bishop_S3_actual_undo_preserves_true_radial_boundary_assignments
end CannasHarness.Smooth.Ch11HoferNativeBubble
