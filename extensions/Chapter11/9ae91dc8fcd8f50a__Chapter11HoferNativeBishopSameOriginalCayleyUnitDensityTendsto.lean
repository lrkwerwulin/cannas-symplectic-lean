import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalHorizontalArea
import CannasHarness.Chapter11HoferNativeBishopSameHalfCayleyNativeJets
import CannasHarness.Chapter11HoferNativeBishopActualFixedOpenCayleyFatou
import CannasHarness.Chapter11HoferNativeBishopSameOriginalCayleySmoothSigned

/-! Pointwise convergence of the *original* same-row Cayley unit
density, on the genuine strict-left domain. The already verified
native half-coordinate jets are converted by the exact positive
source dilation and unit cutoff, not by a new subsequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_bounded_Cayley_same_original_unit_density_tendsto
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (z : P) (hz : z∈nativeHoferCROpenLeft) :
    let m := fun n=>σ (L.τ n)
    let G := F.reindex (fun n=>m n+S.tail)
    let b := fun n=>S.center (m n)
    let ρ := fun n=>S.scale (m n)
    Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity G b ρ A n z)
      atTop (𝓝 (actualHoferDensity α L.v (fun x=>(L.g x).1) unitHoferCutoff.toFun z)) := by
  let U := nativeHoferCROpenLeft
  let hU := native_hofer_CR_open_left_isOpen
  let m := fun n=>σ (L.τ n)
  let G := F.reindex (fun n=>m n+S.tail)
  let b := fun n=>S.center (m n)
  let ρ := fun n=>S.scale (m n)
  let u := nativeHoferBishopCayleyProjection G b ρ
  let a := nativeHoferBishopCayleyFixedHeight G b ρ A
  let v := fun x=>L.v (nativeBishopCayleyHalfScale x)
  let aHalf := fun x=>(L.clampedHalfObservation x).1
  let a₀ := fun x=>(L.g x).1
  let z' := nativeBishopCayleyDoubleScale z
  have hz' : z'∈U := native_bishop_cayley_double_scale_open_left hz
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (m n)
  have hSub : U⊆{x : P|x.1≤0} := fun x hx=>(show x.1<0 from hx).le
  have hRows (n : ℕ) : ContMDiffOn IP IE ∞ (u n) U ∧ ContDiffOn ℝ ∞ (a n) U :=
    let h := actual_native_bishop_Cayley_smooth_fixed_height_closed_left G hr b ρ A hρ n
    ⟨h.1.mono hSub,h.2.mono hSub⟩
  have hHalfRows (n : ℕ) := L.true_half_rows_smooth_signed_CR hr hX hJJ n
  obtain ⟨hHs,hHt,_⟩ := L.actual_bounded_Cayley_same_half_native_smooth_signed hr hj hEmb hInj hα hX hJ hJJ hJs
  obtain ⟨hGs,hGt,_⟩ :=
    L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed hr hj hEmb hInj hα hX hJ hJJ hJs
  have hav : ContDiffOn ℝ ∞ aHalf U := contDiff_fst.comp_contDiffOn hHs
  have hv : ContMDiffOn IP IE ∞ v U := contMDiff_snd.comp_contMDiffOn hHt
  have ha₀ : ContDiffOn ℝ ∞ a₀ U := contDiff_fst.comp_contDiffOn hGs
  have hv₀ : ContMDiffOn IP IE ∞ L.v U := contMDiff_snd.comp_contMDiffOn hGt
  have hAff : nativeBubbleAffine 0 (1/2) z'=z := by
    rw [←native_bishop_cayley_half_scale_apply]
    exact native_bishop_cayley_half_scale_twice z
  have hzA : nativeBubbleAffine 0 (1/2) z'∈U := hAff.symm ▸ hz
  let dH := fun n=>actualHoferDensity α (L.halfProjection n) (L.halfHeight n) unitHoferCutoff.toFun z'
  let d₀ := actualHoferDensity α v aHalf unitHoferCutoff.toFun z'
  have hHalf : Tendsto dH atTop (𝓝 d₀) := by
    obtain ⟨hA,hD⟩ := L.actual_bounded_Cayley_same_half_native_first_jets_on_left
      hr hj hEmb hInj hα hX hJ hJJ hJs z' hz'
    have h := native_bishop_actual_cutoff_jet_limit_at_one_point α hα unitHoferCutoff z' hA hD
    rw [←native_bubble_cutoff_jet_is_actual α hα v aHalf hU hv hav unitHoferCutoff z' hz'] at h
    exact h.congr (fun n=>(native_bubble_cutoff_jet_is_actual α hα (L.halfProjection n) (L.halfHeight n)
      hU (hHalfRows n).1 (hHalfRows n).2.1 unitHoferCutoff z' hz').symm)
  have hWhole (n : ℕ) : 4*dH n=nativeHoferBishopSameCayleyUnitDensity G b ρ A n z := by
    have hu : nativeBubbleProjection (u n) 0 (1/2)=L.halfProjection n := by
      funext x
      change u n (nativeBubbleAffine 0 (1/2) x)=L.halfProjection n x
      rw [←native_bishop_cayley_half_scale_apply]
      rfl
    have ha : nativeBubbleHeight (a n) 0 (1/2) 0=L.halfHeight n := by
      funext x
      change a n (nativeBubbleAffine 0 (1/2) x)-0=L.halfHeight n x
      rw [sub_zero,←native_bishop_cayley_half_scale_apply]
      rfl
    have h := native_bubble_cutoff_density_transport α hα (u n) (a n) hU (hRows n).1 (hRows n).2
      0 (1/2) 0 unitHoferCutoff z' hzA
    rw [hu,ha,hAff] at h
    change dH n=(1/2:ℝ)^2*nativeHoferBishopSameCayleyUnitDensity G b ρ A n z at h
    rw [h]
    ring
  have hLim : 4*d₀=actualHoferDensity α L.v a₀ unitHoferCutoff.toFun z := by
    have hvHalf : nativeBubbleProjection L.v 0 (1/2)=v := by
      funext x
      change L.v (nativeBubbleAffine 0 (1/2) x)=L.v (nativeBishopCayleyHalfScale x)
      rw [native_bishop_cayley_half_scale_apply]
    have h := native_bubble_cutoff_density_transport α hα L.v a₀ hU hv₀ ha₀
      0 (1/2) 0 unitHoferCutoff z' hzA
    rw [hvHalf,hAff] at h
    change d₀=(1/2:ℝ)^2*actualHoferDensity α L.v a₀ unitHoferCutoff.toFun z at h
    rw [h]
    ring
  change Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity G b ρ A n z)
    atTop (𝓝 (actualHoferDensity α L.v a₀ unitHoferCutoff.toFun z))
  have h := hHalf.const_mul 4
  rw [hLim] at h
  exact h.congr hWhole

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_original_unit_density_tendsto
end CannasHarness.Smooth.Ch11HoferNativeBubble

