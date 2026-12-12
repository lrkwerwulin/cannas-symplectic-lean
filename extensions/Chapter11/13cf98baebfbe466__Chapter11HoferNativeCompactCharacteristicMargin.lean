import CannasHarness.Chapter11HoferNativeCharacteristicAdaptedTangentFrame

/-! Quantitative noncharacteristic separation on a compact regular
patch of the actual disk, plus an open buffer. No nonlinear bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeCharacteristicColumn (α : Form E M 1) (ι : P→M) (v p : P) : ℝ :=
  Form.eval₁ α (ι p) (mfderiv IP IE ι p v)

def nativeCharacteristicColumnMax (α : Form E M 1) (ι : P→M) (p : P) : ℝ :=
  max |nativeCharacteristicColumn α ι domainS p| |nativeCharacteristicColumn α ι domainT p|

theorem native_characteristic_column_continuousOn (α : Form E M 1) (hα : α.IsSmooth)
    (ι : P→M) {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U) (v : P) :
    ContinuousOn (nativeCharacteristicColumn α ι v) U := by
  have hEval : Continuous (fun A : P [⋀^Fin 1]→L[ℝ]ℝ=>A ![v]) :=
    continuous_eval_const (![v] : Fin 1→P)
  have hf : nativeCharacteristicColumn α ι v=(fun p : P=>(Form.pullback (E:=P) ι α p) ![v]) := by
    funext x
    change (α (ι x)) ![mfderiv IP IE ι x v] =
      (α (ι x)) (fun i=>mfderiv IP IE ι x (![v] i))
    congr 1
    funext i
    fin_cases i
    rfl
  rw [hf]
  intro p hp
  exact (hEval.continuousAt.comp (actual_local_pullback_contDiffAt α hα ι hU hι p hp).continuousAt).continuousWithinAt

theorem native_characteristic_column_max_continuousOn (α : Form E M 1) (hα : α.IsSmooth)
    (ι : P→M) {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U) :
    ContinuousOn (nativeCharacteristicColumnMax α ι) U :=
  continuous_max.comp_continuousOn
    ((native_characteristic_column_continuousOn α hα ι hU hι domainS).abs.prodMk
      (native_characteristic_column_continuousOn α hα ι hU hι domainT).abs)

omit [IsManifold IE ∞ M] in
theorem native_characteristic_column_max_pos_iff (α : Form E M 1) (ι : P→M) (p : P) :
    0<nativeCharacteristicColumnMax α ι p ↔ ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0 := by
  let A : P→L[ℝ]ℝ := (nativeHoferContactCovector α (ι p)).comp
    (nativeCharacteristicDiskDerivative (E:=E) ι p)
  have hA (v : P) : A v=nativeCharacteristicColumn α ι v p := by
    change nativeHoferContactCovector α (ι p) (mfderiv IP IE ι p v) =
      Form.eval₁ α (ι p) (mfderiv IP IE ι p v)
    rw [native_hofer_contact_covector_apply]
  change 0<max |nativeCharacteristicColumn α ι domainS p| |nativeCharacteristicColumn α ι domainT p| ↔ _
  rw [←hA,←hA,lt_max_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨domainS,fun he=>by simp only [hA,nativeCharacteristicColumn,he,abs_zero,lt_self_iff_false] at h⟩
    · exact ⟨domainT,fun he=>by simp only [hA,nativeCharacteristicColumn,he,abs_zero,lt_self_iff_false] at h⟩
  · rintro ⟨v,hv⟩
    by_contra h
    have hn : (¬ (0 < |A domainS|)) ∧ (¬ (0 < |A domainT|)) := not_or.mp h
    have hs : A domainS=0 := abs_nonpos_iff.mp (le_of_not_gt hn.1)
    have ht : A domainT=0 := abs_nonpos_iff.mp (le_of_not_gt hn.2)
    have hdecomp : v=v.1 • domainS+v.2 • domainT := by
      apply Prod.ext <;> simp [domainS,domainT,smul_eq_mul]
    have hzero : A v=0 := by
      nth_rw 1 [hdecomp]
      simp only [map_add,map_smul,hs,ht,smul_zero,add_zero]
    exact hv ((hA v).symm.trans hzero)

/-- A single positive constant on a compact regular set, and on an
actual open buffer of that set in the given smooth disk coordinates. -/
theorem actual_native_compact_characteristic_column_margin
    (α : Form E M 1) (hα : α.IsSmooth) (ι : P→M) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K) (hReg : K⊆nativeCharacteristicRegularPatch α ι U) :
    ∃ ε : ℝ,0<ε ∧ ∃ V : Set P,IsOpen V ∧ K⊆V ∧ V⊆U ∧
      ∀ p∈V,ε≤nativeCharacteristicColumnMax α ι p := by
  classical
  let f := nativeCharacteristicColumnMax α ι
  have hf : ContinuousOn f U := native_characteristic_column_max_continuousOn α hα ι hU hι
  have hKU : K⊆U := fun _ hp=>(hReg hp).1
  by_cases hN : K.Nonempty
  · obtain ⟨p,hp,hMin⟩ := hK.exists_isMinOn hN (hf.mono hKU)
    have hPos : 0<f p := (native_characteristic_column_max_pos_iff α ι p).mpr (hReg hp).2
    let ε := f p/2
    let V : Set P := U∩f ⁻¹' Ioi ε
    have hε : 0<ε := half_pos hPos
    have hεlt : ε<f p := half_lt_self hPos
    refine ⟨ε,hε,V,hf.isOpen_inter_preimage hU isOpen_Ioi,?_,inter_subset_left,?_⟩
    · intro z hz
      exact ⟨hKU hz,hεlt.trans_le (hMin hz)⟩
    · intro z hz
      exact (show ε<f z from hz.2).le
  · refine ⟨1,zero_lt_one,∅,isOpen_empty,?_,empty_subset _,?_⟩
    · intro p hp
      exact (hN ⟨p,hp⟩).elim
    · intro p hp
      exact hp.elim

#print axioms native_characteristic_column_continuousOn
#print axioms native_characteristic_column_max_pos_iff
#print axioms actual_native_compact_characteristic_column_margin
end CannasHarness.Smooth.Ch11HoferNativeBoundary
