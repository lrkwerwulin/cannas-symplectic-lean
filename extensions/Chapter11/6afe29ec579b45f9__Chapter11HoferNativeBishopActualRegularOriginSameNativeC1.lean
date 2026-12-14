import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginReflectedC1

/-! On the true left of the same chart, the extracted reflected limit
is the previously given native C⁰ limit. Its genuine local C¹
extension is native via the actual forward chart. Nothing is
asserted about other seam points or the original C⁰ map off the left. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22900000
set_option synthInstance.maxHeartbeats 1310000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_native_origin_limit_has_C1_extension_via_true_reflection
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w) :
    ∃ R>0, R<B.R ∧ ∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      let Q := B.originChart
      let Γ := closedBall (0:P) (R/128)
      let Ω := ball (0:P) (R/128)
      NativeHoferCRFixedWindowC1Limit (0:P) (R/128) (closedBall (0:W) B.δ) B.speed.toNNReal
        (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg ∧
      StrictMono (fun n=>σ (L.τ (ψ n+n₀))+S.tail) ∧
      EqOn g (fun z=>Q.symm (L.trueOriginCayleyLimit z)) (Γ∩nativeBishopClosedCayleyLeft) ∧
      ContMDiffOn IP IC 1 (fun z=>Q (g z)) Ω ∧
      EqOn (fun z=>Q (g z)) L.trueOriginCayleyLimit (Γ∩nativeBishopClosedCayleyLeft) ∧
      (∀ z∈Γ,z.1=0→(g z).2=0) ∧
      ∀ z∈Ω,fderiv ℝ g z domainT=
        nativeHoferCRSharedReflectedCoefficient B.originCoefficient g z (fderiv ℝ g z domainS) := by
  obtain ⟨R,hR,hRB,n₀,ψ,g,Dg,hG,hTrace,hCR⟩ := B.actual_true_origin_reflected_C1_subsequence hr hX hJ hJJ
  let Q := B.originChart
  let Γ := closedBall (0:P) (R/128)
  let Ω := ball (0:P) (R/128)
  let v := fun n=>B.originCoordinates (n+n₀)
  let f := fun n=>nativeHoferEvenOddExtension (v n)
  let k := fun n=>ψ n+n₀
  have hK : StrictMono k := fun _ _ h=>Nat.add_lt_add_right (hG.strict_subsequence h) _
  have hOrig : StrictMono (fun n=>σ (L.τ (k n))+S.tail) := L.strict_actual.comp hK
  have hSub : Γ⊆closedBall (0:P) B.R := closedBall_subset_closedBall (by linarith)
  have hY (z : P) (hz : z∈Γ∩nativeBishopClosedCayleyLeft) :
      L.trueOriginCayleyLimit z∈Q.target :=
    (B.limit_range z ⟨hSub hz.1,hz.2⟩).1
  have hSame : EqOn g (fun z=>Q.symm (L.trueOriginCayleyLimit z)) (Γ∩nativeBishopClosedCayleyLeft) := by
    intro z hz
    have hV := (L.value_tend ‖z‖).tendsto_at ⟨mem_closedBall_zero_iff.mpr le_rfl,hz.2⟩
    have ha : Tendsto (fun n=>(L.trueOriginCayleyRows n z).1) atTop (𝓝 (L.g z).1) :=
      (continuous_fst.tendsto (L.g z)).comp hV
    have hL : Tendsto (fun n=>L.trueOriginCayleyRows n z) atTop (𝓝 (L.trueOriginCayleyLimit z)) :=
      ha.prodMk_nhds (L.native_projection_tend z hz.2)
    have hQ := ((Q.continuousOn_symm _ (hY z hz)).continuousAt (Q.open_target.mem_nhds (hY z hz))).tendsto
    have hC : Tendsto (fun n=>Q.symm (L.trueOriginCayleyRows (k n) z)) atTop
        (𝓝 (Q.symm (L.trueOriginCayleyLimit z))) := hQ.comp (hL.comp hK.tendsto_atTop)
    apply tendsto_nhds_unique (hG.values_uniform.tendsto_at hz.1)
    exact hC.congr (fun n=>(native_hofer_even_odd_left (v (ψ n)) hz.2).symm)
  have hMap : MapsTo g Ω Q.source := by
    intro z hz
    rw [show Q.source=ball (0:W) B.s from B.source_eq]
    exact closedBall_subset_ball B.δ_lt (hG.values_in_range (ball_subset_closedBall hz))
  have hNative : ContMDiffOn IP IC 1 (fun z=>Q (g z)) Ω :=
    (B.forward_smooth.of_le (show (1:ℕ∞ω)≤∞ by simp)).comp hG.c1.contMDiffOn hMap
  have hExact : EqOn (fun z=>Q (g z)) L.trueOriginCayleyLimit (Γ∩nativeBishopClosedCayleyLeft) := by
    intro z hz
    change Q (g z)=L.trueOriginCayleyLimit z
    rw [hSame hz,Q.right_inv (hY z hz)]
  exact ⟨R,hR,hRB,n₀,ψ,g,Dg,hG,hOrig,hSame,hNative,hExact,hTrace,hCR⟩

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_native_origin_limit_has_C1_extension_via_true_reflection
end CannasHarness.Smooth.Ch11HoferNativeBubble
