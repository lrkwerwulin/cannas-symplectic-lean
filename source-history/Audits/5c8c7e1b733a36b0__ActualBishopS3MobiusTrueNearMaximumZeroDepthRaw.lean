import CannasHarness.Chapter11HoferNativeBishopS3MobiusActualZeroDepthBranch

/-! Literal original metric/radial boundary depths and actual native
same-family unweighted zero-depth extraction. No normalization as
in any external proof is added. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Function Metric Topology Manifold Bundle
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "S3" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
private abbrev F₀ := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "j" => (Subtype.val : S3→E₄)
local notation "G" => nativeBishopS3MobiusOriginalGradient
local notation "ι" => nativeHoferS3PlaneProjection

theorem actual_standard_S3_mobius_true_old_selector_depth_quantified_raw
    (S : NativeHoferUnweightedDiskSelection 1 G) :
    ∃ C>0,∀ n,
      let b := S.center n
      let scale := S.scale n
      let d := (1-‖Complex.equivRealProdCLM.symm b‖)/scale
      0<d ∧ d≤C/(↑(n+S.tail)+2) ∧
        infDist b {z : P|nativeHoferRadiusSq z=1^2}/scale≤C/(↑(n+S.tail)+2) := by
  obtain ⟨C,hC,h⟩ := actual_native_bishop_S3_mobius_every_true_nearmax_original_depth_vanishes S
  refine ⟨C,hC,?_⟩
  intro n
  have hs : C*nativeBishopS3ShrinkingMobiusRadius (n+S.tail)=C/(↑(n+S.tail)+2) := by
    rw [nativeBishopS3ShrinkingMobiusRadius,←mul_div_assoc,mul_one]
  have hN := h n
  dsimp only at hN
  rw [hs] at hN
  exact hN

theorem actual_standard_S3_mobius_same_unweighted_family_zero_depth_and_singular_trace_raw :
    ∃ S : NativeHoferUnweightedDiskSelection 1 G,
      ∃ L : NativeBishopActualBoundedDepthCayleyC0 F₀ j 0 S id,
        L.d=0 ∧ (0:P)∈nativeHoferRoundClosedDisk 1 ∧ L.v 0=ι 0 ∧
        (∀ v : P,Form.eval₁ actualWeinsteinStandardAlphaS3 (ι 0) (mfderiv IP IS ι 0 v)=0) ∧
        (∀ z : P,z.1≤0→L.g z=((0:ℝ),(ι 0).val) ∧ L.v z=ι 0) ∧
        (∀ n,
          let k := L.τ n
          let scale := S.scale k
          let b := S.center k
          let Z := nativeCayleyOriginalCenterPoint 1 scale b
          let T := nativeCayleyDiskChart 1 scale (nativeCayleyRadialDir b)
          let O := fun z : P=>(F₀.height (k+S.tail) (T z)-(F₀.boundaryHeight (k+S.tail)-0),
            (F₀.projection (k+S.tail) (T z)).val)
          Z.1<0 ∧ (1/16:ℝ)≤‖fderiv ℝ O Z‖) :=
  actual_native_bishop_S3_mobius_has_extracted_zero_depth_characteristic_singular_branch

#print axioms actual_standard_S3_mobius_true_old_selector_depth_quantified_raw
#print axioms actual_standard_S3_mobius_same_unweighted_family_zero_depth_and_singular_trace_raw
