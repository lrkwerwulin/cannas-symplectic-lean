import CannasHarness.Chapter11HoferNative61StandardMobiusGeometry
import CannasHarness.Chapter11HoferNative61LiteralLiftedGradientMetric

/-! On the actual round Cartesian disk the same true preimage is
interior. Both original differentiated columns are transformed by
the exact complex multiplier, including the sign of its quarter turn. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Complex Function Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "CE" => Complex.equivRealProdCLM

def nativeHofer61CartesianMobius (b phase : ℂ) (z : P) : P :=
  CE (nativeHofer61StandardMobius b phase (Complex.equivRealProdCLM.symm z))

def nativeHofer61CartesianMobiusPreimage (b phase : ℂ) (q : P) : P :=
  CE (nativeHofer61MobiusPreimage b phase (Complex.equivRealProdCLM.symm q))

def nativeHofer61CartesianMobiusMultiplier (b phase : ℂ) (z : P) : ℂ :=
  nativeHofer61MobiusMultiplier b phase (Complex.equivRealProdCLM.symm z)

theorem native_hofer_61_actual_round_interior_iff (q : P) :
    q∈nativeHoferRoundDisk 1↔‖Complex.equivRealProdCLM.symm q‖<1 := by
  change nativeHoferRadiusSq q<(1:ℝ)^2↔_
  rw [native_round_radius_sq_of_prod]
  exact sq_lt_sq₀ (norm_nonneg _) zero_le_one

theorem native_hofer_61_cartesian_actual_mobius_derivative
    {b phase : ℂ} (hb : ‖b‖<1) {z : P} (hz : z∈nativeHoferRoundDisk 1) :
    HasFDerivAt (nativeHofer61CartesianMobius b phase)
      (nativeCayleyProdMultiplier (nativeHofer61CartesianMobiusMultiplier b phase z)) z := by
  have hw := ((native_hofer_61_actual_round_interior_iff z).mp hz).le
  have hDen := native_hofer_61_true_disk_denom_nonzero hb hw
  have hD := (native_hofer_61_standard_mobius_complex_actual_derivative b phase
    (Complex.equivRealProdCLM.symm z) hDen).hasFDerivAt.restrictScalars ℝ
  exact Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp z
    (hD.comp z Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)

theorem native_hofer_61_preimage_of_actual_cartesian_interior_point
    {b phase : ℂ} (hb : ‖b‖<1) (hPhase : ‖phase‖=1) {q : P} (hq : q∈nativeHoferRoundDisk 1) :
    let z := nativeHofer61CartesianMobiusPreimage b phase q
    let d := nativeHofer61CartesianMobiusMultiplier b phase z
    z∈nativeHoferRoundDisk 1 ∧ nativeHofer61CartesianMobius b phase z=q ∧
      HasFDerivAt (nativeHofer61CartesianMobius b phase) (nativeCayleyProdMultiplier d) z ∧
      ‖d‖=‖1+star b*(star phase*Complex.equivRealProdCLM.symm q)‖^2/nativeHofer61CenterGap b ∧
      (1-‖Complex.equivRealProdCLM.symm q‖)^2/nativeHofer61CenterGap b≤‖d‖ := by
  let w := Complex.equivRealProdCLM.symm q
  let z := nativeHofer61CartesianMobiusPreimage b phase q
  have hW : ‖w‖<1 := (native_hofer_61_actual_round_interior_iff q).mp hq
  obtain ⟨hZ,hM,_,hEq,hLe⟩ := native_hofer_61_standard_mobius_derivative_at_true_preimage hb hPhase hW
  have hU : Complex.equivRealProdCLM.symm z=nativeHofer61MobiusPreimage b phase w :=
    Complex.equivRealProdCLM.symm_apply_apply _
  have hz : z∈nativeHoferRoundDisk 1 := by
    apply (native_hofer_61_actual_round_interior_iff z).mpr
    rw [hU]
    exact hZ
  have hPhi : nativeHofer61CartesianMobius b phase z=q := by
    change CE (nativeHofer61StandardMobius b phase (Complex.equivRealProdCLM.symm z))=_
    rw [hU,hM]
    exact Complex.equivRealProdCLM.apply_symm_apply q
  refine ⟨hz,hPhi,native_hofer_61_cartesian_actual_mobius_derivative hb hz,?_,?_⟩
  · change ‖nativeHofer61MobiusMultiplier b phase (Complex.equivRealProdCLM.symm z)‖=_
    rw [hU]
    exact hEq
  · change _≤‖nativeHofer61MobiusMultiplier b phase (Complex.equivRealProdCLM.symm z)‖
    rw [hU]
    exact hLe

theorem native_hofer_61_actual_multiplier_euclidean_columns (d : ℂ) :
    nativeCayleyProdMultiplier d domainS=d.re•domainS+d.im•domainT ∧
    nativeCayleyProdMultiplier d domainT=(-d.im)•domainS+d.re•domainT := by
  obtain ⟨hS,hT⟩ := native_cayley_prod_multiplier_columns d
  rw [hS] at hT ⊢
  rw [hT]
  exact ⟨by
      apply Prod.ext
      · change d.re=d.re*1+d.im*0
        ring
      · change d.im=d.re*0+d.im*1
        ring,by
      apply Prod.ext
      · change -d.im=(-d.im)*1+d.re*0
        ring
      · change d.re=(-d.im)*0+d.re*1
        ring⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_hofer_61_original_lift_both_actual_columns_after_complex_multiplier
    (u : P→M) (a : P→ℝ) (φ : P→P) {q z : P} {d : ℂ}
    (hq : φ z=q) (hφ : HasFDerivAt φ (nativeCayleyProdMultiplier d) z)
    (hu : MDifferentiableAt IP IE u q) (ha : DifferentiableAt ℝ a q) :
    let V := nativeHofer61ActualLiftedColumn (E:=E) u a q domainS
    let W := nativeHofer61ActualLiftedColumn (E:=E) u a q domainT
    nativeHofer61ActualLiftedColumn (E:=E) (u∘φ) (a∘φ) z domainS=d.re•V+d.im•W ∧
    nativeHofer61ActualLiftedColumn (E:=E) (u∘φ) (a∘φ) z domainT=(-d.im)•V+d.re•W := by
  have hu' : MDifferentiableAt IP IE u (φ z) := by rwa [hq]
  have hMf : mfderiv IP IP φ z=nativeCayleyProdMultiplier d := hφ.hasMFDerivAt.mfderiv
  have hU := mfderiv_comp z hu' hφ.hasMFDerivAt.mdifferentiableAt
  rw [hq,hMf] at hU
  have ha' : HasFDerivAt a (fderiv ℝ a q) (φ z) := by rw [hq]; exact ha.hasFDerivAt
  have hA := (ha'.comp z hφ).fderiv
  have hCols := native_hofer_61_actual_multiplier_euclidean_columns d
  have hEq (v : P) : nativeHofer61ActualLiftedColumn (E:=E) (u∘φ) (a∘φ) z v=
      nativeHofer61ActualLiftedColumn (E:=E) u a q (nativeCayleyProdMultiplier d v) := by
    exact Prod.ext (congrArg (fun L : P→L[ℝ]ℝ=>L v) hA)
      (congrArg (fun L : P→L[ℝ]E=>L v) hU)
  refine ⟨?_,?_⟩
  · rw [hEq,hCols.1]
    apply Prod.ext
    · change fderiv ℝ a q (d.re•domainS+d.im•domainT)=d.re•(fderiv ℝ a q domainS)+d.im•(fderiv ℝ a q domainT)
      rw [map_add,map_smul,map_smul]
    · change mfderiv IP IE u q (d.re•domainS+d.im•domainT)=d.re•(mfderiv IP IE u q domainS)+d.im•(mfderiv IP IE u q domainT)
      rw [map_add,map_smul,map_smul]
  · rw [hEq,hCols.2]
    apply Prod.ext
    · change fderiv ℝ a q ((-d.im)•domainS+d.re•domainT)=(-d.im)•(fderiv ℝ a q domainS)+d.re•(fderiv ℝ a q domainT)
      rw [map_add,map_smul,map_smul]
    · change mfderiv IP IE u q ((-d.im)•domainS+d.re•domainT)=(-d.im)•(mfderiv IP IE u q domainS)+d.re•(mfderiv IP IE u q domainT)
      rw [map_add,map_smul,map_smul]

#print axioms native_hofer_61_preimage_of_actual_cartesian_interior_point
#print axioms native_hofer_61_actual_multiplier_euclidean_columns
#print axioms native_hofer_61_original_lift_both_actual_columns_after_complex_multiplier
end CannasHarness.Smooth.Ch11HoferNativeBubble
