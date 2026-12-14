import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginSameNativeC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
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

theorem actual_original_positive_depth_same_native_origin_C1_extension_raw
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      let k := fun n=>σ (L.τ (ψ n+n₀))
      let T := fun n=>nativeCayleyDiskChart r (S.scale (k n)) (nativeCayleyRadialDir (S.center (k n)))
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let f := fun n=>nativeHoferEvenOddExtension (fun z=>Q.symm
        (F.height (k n+S.tail) (T n z)-(F.boundaryHeight (k n+S.tail)-A),F.projection (k n+S.tail) (T n z)))
      StrictMono (fun n=>k n+S.tail) ∧
      TendstoUniformlyOn f g atTop (closedBall (0:P) (R/128)) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (f n)) Dg atTop (closedBall (0:P) (R/128)) ∧
      ContDiffOn ℝ 1 g (ball (0:P) (R/128)) ∧
      ContMDiffOn IP IC 1 (fun z=>Q (g z)) (ball (0:P) (R/128)) ∧
      (∀ z∈closedBall (0:P) (R/128),z.1≤0→Q (g z)=((L.g z).1,L.v z)) ∧
      (∀ z∈closedBall (0:P) (R/128),z.1=0→(g z).2=0) ∧
      (∀ z∈ball (0:P) (R/128),HasFDerivAt g (Dg z) z ∧ fderiv ℝ g z domainT=
        nativeHoferCRSharedReflectedCoefficient
          (B.chart.pulledOperator (nativeHoferAmbientCoordinateJ α X J (ι B.c))) g z
          (fderiv ℝ g z domainS)) := by
  obtain ⟨R,hR,_,n₀,ψ,g,Dg,hG,hMono,_,hExt,hSame,hTrace,hCR⟩ :=
    B.actual_same_native_origin_limit_has_C1_extension_via_true_reflection hr hX hJ hJJ
  exact ⟨R,hR,n₀,ψ,g,Dg,hMono,hG.values_uniform,hG.derivatives_uniform,hG.c1,hExt,
    (fun z hz hzL=>hSame ⟨hz,hzL⟩),hTrace,fun z hz=>⟨hG.has_derivative z hz,hCR z hz⟩⟩

#print axioms actual_original_positive_depth_same_native_origin_C1_extension_raw
