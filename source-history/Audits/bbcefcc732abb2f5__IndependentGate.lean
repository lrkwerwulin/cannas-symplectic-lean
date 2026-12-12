import CannasHarness.Chapter09CompactNativeLocalAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasCompactLocalAdditionIndependentGate
open CannasHarness.Smooth
open Ch09ChartCutoffTangentCoefficient Ch09NativeChartShift
open Ch09ChartShiftZeroDerivative Ch09FiniteChartLocalAddition Ch09CompactNativeLocalAddition
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.tangent IE

theorem raw_actual_joint_shift_derivative (c : M) (ρ : M→ℝ)
    (hs : tsupport ρ⊆(chartAt E c).source) (p : M) :
    HasMFDerivAt ((IE).prod IE) IE
      (fun z : E×M=>shift c ρ ((⟨p,z.1⟩ : TangentBundle IE M),z.2)) (0,p)
      (ρ p • ContinuousLinearMap.fst ℝ E E+ContinuousLinearMap.snd ℝ E E) :=
  shift_zero_joint_hasMFDerivAt c ρ hs p

theorem raw_cutoff_coefficient_boundary_smooth (c : M) (ρ : M→ℝ)
    (hρ : ContMDiff IE IR ∞ ρ) (hs : tsupport ρ⊆(chartAt E c).source) :
    ContMDiff IT IE ∞ (coefficient (E := E) c ρ) ∧
      (∀ p : M,coefficient c ρ (⟨p,0⟩ : TangentBundle IE M)=0) :=
  ⟨coefficient_smooth c ρ hρ hs,coefficient_at_zero c ρ⟩

theorem raw_all_intermediate_domains (L : List (Data (E := E) (M := M))) :
    IsOpen (valid L) ∧
      (∀ p : M,(⟨p,0⟩ : TangentBundle IE M)∈valid L) ∧
      ContMDiffOn IT IE ∞ (compose L) (valid L) ∧
      (∀ p : M,compose L (⟨p,0⟩ : TangentBundle IE M)=p) ∧
      ∀ p : M,HasMFDerivAt IE IE
        (fun v : E=>compose L (⟨p,v⟩ : TangentBundle IE M)) 0
        (weightSum L p • ContinuousLinearMap.id ℝ E) :=
  ⟨(compose_open_and_smooth L).1,valid_zero L,(compose_open_and_smooth L).2,
    compose_zero L,compose_vertical_hasMFDerivAt L⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

theorem raw_original_compact_data_only (K : Set M) (hK : IsCompact K) :
    ∃ (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)),
      IsOpen O ∧ (∀ p : M,(⟨p,0⟩ : TangentBundle IE M)∈O) ∧
      ContMDiffOn IT IE ∞ A O ∧
      (∀ p : M,A (⟨p,0⟩ : TangentBundle IE M)=p) ∧
      ∀ p∈K,HasMFDerivAt IE IE
        (fun v : E=>A (⟨p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E) := by
  exact exists_native_local_addition_along_compact (E := E) K hK


theorem raw_finite_partition_is_constructed (K : Set M) (hK : IsCompact K) :
    ∃ L : List (Data (E := E) (M := M)),∀ p∈K,weightSum L p=1 :=
  exists_finite_chart_data (E := E) K hK

theorem raw_every_zero_fixed_not_only_compact_set (K : Set M) (hK : IsCompact K) :
    ∃ (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)),
      IsOpen O ∧ ContMDiffOn IT IE ∞ A O ∧
      ∀ p : M,(⟨p,0⟩ : TangentBundle IE M)∈O ∧ A (⟨p,0⟩ : TangentBundle IE M)=p := by
  obtain ⟨A,O,hO,hzero,hsm,hfix,_⟩ := exists_native_local_addition_along_compact (E := E) K hK
  exact ⟨A,O,hO,hsm,fun p=>⟨hzero p,hfix p⟩⟩

theorem raw_actual_identity_vertical_no_witness (K : Set M) (hK : IsCompact K) :
    ∃ (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)),
      IsOpen O ∧ ContMDiffOn IT IE ∞ A O ∧
      ∀ p∈K,HasMFDerivAt IE IE (fun v : E=>A (⟨p,v⟩ : TangentBundle IE M)) 0
        (ContinuousLinearMap.id ℝ E) := by
  obtain ⟨A,O,hO,_,hsm,_,hder⟩ := exists_native_local_addition_along_compact (E := E) K hK
  exact ⟨A,O,hO,hsm,hder⟩

theorem raw_singleton_noncompact_ambient (p : M) :
    ∃ (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)),
      IsOpen O ∧ (⟨p,0⟩ : TangentBundle IE M)∈O ∧ ContMDiffOn IT IE ∞ A O ∧
      A (⟨p,0⟩ : TangentBundle IE M)=p ∧
      HasMFDerivAt IE IE (fun v : E=>A (⟨p,v⟩ : TangentBundle IE M)) 0
        (ContinuousLinearMap.id ℝ E) := by
  obtain ⟨A,O,hO,hz,hsm,hfix,hder⟩ :=
    exists_native_local_addition_along_compact (E := E) ({p}:Set M) isCompact_singleton
  exact ⟨A,O,hO,hz p,hsm,hfix p,hder p (mem_singleton p)⟩

theorem raw_empty_compact_set :
    ∃ (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)),
      IsOpen O ∧ (∀ p : M,(⟨p,0⟩ : TangentBundle IE M)∈O) ∧
      ContMDiffOn IT IE ∞ A O ∧ (∀ p : M,A (⟨p,0⟩ : TangentBundle IE M)=p) := by
  obtain ⟨A,O,hO,hz,hsm,hfix,_⟩ :=
    exists_native_local_addition_along_compact (E := E) (∅:Set M) isCompact_empty
  exact ⟨A,O,hO,hz,hsm,hfix⟩

#print axioms raw_actual_joint_shift_derivative
#print axioms raw_cutoff_coefficient_boundary_smooth
#print axioms raw_all_intermediate_domains
#print axioms raw_original_compact_data_only
#print axioms raw_finite_partition_is_constructed
#print axioms raw_every_zero_fixed_not_only_compact_set
#print axioms raw_actual_identity_vertical_no_witness
#print axioms raw_singleton_noncompact_ambient
#print axioms raw_empty_compact_set
end CannasCompactLocalAdditionIndependentGate
