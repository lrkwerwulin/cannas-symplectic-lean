import CannasHarness.Chapter11HoferNativeBishopActualPositiveDepthRegularOriginSeed

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set Filter Function Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

theorem actual_original_positive_depth_origin_regular_filling_same_indices_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d)
    {Q : Set P} (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K⊆Q)
    (hι : ContMDiffOn IP IE ∞ ι Q)
    (hFill : InjOn ι K) (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p)) :
    let k := fun n=>σ (L.τ n)
    let T := fun n=>nativeCayleyDiskChart r (S.scale (k n)) (nativeCayleyRadialDir (S.center (k n)))
    let f := fun n z=>F.filling (k n+S.tail) (T n z)
    ∃ c∈K,ι c=L.v (0:P) ∧ Tendsto (fun n=>f n (0:P)) atTop (𝓝[K] c) ∧
      c∈nativeCharacteristicRegularPatch α ι Q ∧
      ∃ η>0,∃ C>0,
        η/(2*C)≤nativeCharacteristicColumnMax α ι c ∧
        (∀ n,‖fderiv ℝ (f n) (0:P) domainT‖≤C) ∧
        ∀ᶠ n in atTop,
          f n (0:P)∈nativeCharacteristicRegularPatch α ι Q ∧
          η≤fderiv ℝ (fun z=>F.height (k n+S.tail) (T n z)-(F.boundaryHeight (k n+S.tail)-A))
            (0:P) domainS :=
  L.actual_same_positive_depth_origin_has_regular_filling_parameter
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd hQ hK hKQ hι hFill hImm

#print axioms actual_original_positive_depth_origin_regular_filling_same_indices_raw
