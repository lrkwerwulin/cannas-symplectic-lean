import CannasHarness.Chapter11HoferNativeBishopActualZeroDepthSingularLayer

/-! Independent raw check of the same characteristic-singular
filling parameter, physical scaled outward derivative, literal
native horizontal energy, and the original moving observed jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "left" => nativeHoferCROpenLeft
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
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
theorem native_planar_superharmonic_no_strict_interior_minimum_raw
    (w : P→ℝ) {U : Set P} (hU : IsOpen U) (hConn : IsPreconnected U)
    (hSmooth : ContDiffOn ℝ ∞ w U) (hNon : ∀ x∈U,0≤w x)
    (hLap : ∀ x∈U,
      fderiv ℝ (fun y=>fderiv ℝ w y ((1,0):P)) x ((1,0):P)+
      fderiv ℝ (fun y=>fderiv ℝ w y ((0,1):P)) x ((0,1):P)≤0)
    (a : P) (ha : a∈U) (hZero : w a=0) : ∀ x∈U,w x=0 :=
  native_hofer_nonnegative_planar_superharmonic_interior_zero_is_constant w hU hConn hSmooth hNon hLap a ha hZero

theorem actual_singular_original_zero_depth_whole_native_layer_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : L.d=0)
    {O : Set P} (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O)
    (hι : ContMDiffOn IP IE ∞ ι O) (hFill : InjOn ι K) (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (c : P) (hc : c∈K) (hEc : ι c=L.v 0)
    (hSing : ∀ v : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c v)=0) :
    let k := fun n=>σ (L.τ n)
    let ρ := fun n=>S.scale (k n)
    let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (S.center (k n)))
    let f := fun n=>F.filling (k n+S.tail) (T n 0)
    let a := fun z=>(L.g z).1
    let H := fun z=>
      let ξ := reebProjection α X (L.v z) (mfderiv IP IE L.v z domainS)
      Form.eval₂ (Form.exteriorDerivative α) (L.v z) ξ (J (L.v z) ξ)
    let Z := fun n=>nativeCayleyOriginalCenterPoint r (ρ n) (S.center (k n))
    let obs := fun n z=>(F.height (k n+S.tail) (T n z)-(F.boundaryHeight (k n+S.tail)-A),
      j (F.projection (k n+S.tail) (T n z)))
    (∀ n,f n∈K) ∧ Tendsto f atTop (𝓝[K] c) ∧
    Tendsto (fun n=>nativeCharacteristicColumnMax α ι (f n)) atTop (𝓝 0) ∧
    (∃ C>0,∀ n,‖fderiv ℝ (fun z=>F.filling (k n+S.tail) (T n z)) (0:P) domainT‖≤C) ∧
    Tendsto (fun n=>ρ n*fderiv ℝ (F.height (k n+S.tail)) (T n 0) (r⁻¹ • T n 0)) atTop (𝓝 0) ∧
    (∀ z∈{z : P|z.1<0},H z=0) ∧ (∫⁻ z in {z : P|z.1<0},ENNReal.ofReal (H z) ∂volume)=0 ∧
    (∀ t>0,let x : P := (-t,0)
      a x=A ∧ fderiv ℝ a x=0 ∧ mfderiv IP IE L.v x=0) ∧
    (∀ W : Set P,IsCompact W→W⊆{z : P|z.1<0}→
      Tendsto (fun n=>∫ y in T n '' W,nativeHoferBishopOriginalHorizontal F (k n+S.tail) y) atTop (𝓝 0)) ∧
    (∀ (z : P),z.1≤0→L.g z=(A,j (ι c)) ∧ L.v z=ι c) ∧
    (∀ z∈{z : P|z.1<0},fderiv ℝ L.g z=0 ∧ fderiv ℝ a z=0 ∧ mfderiv IP IE L.v z=0) ∧
    (∀ φ : AdmissibleHoferCutoff,
      (∫⁻ z in {z : P|z.1<0},ENNReal.ofReal (actualHoferDensity α L.v a φ.toFun z) ∂volume)=0) ∧
    Tendsto Z atTop (𝓝 (0:P)) ∧
    Tendsto (fun n=>F.boundaryHeight (k n+S.tail)-F.height (k n+S.tail) (S.center (k n))) atTop (𝓝 0) ∧
    (∀ n,Z n∈{z : P|z.1<0} ∧ T n (Z n)=S.center (k n) ∧
      (1/16:ℝ)≤‖fderiv ℝ (obs n) (Z n)‖) ∧
    ∀ (ψ : ℕ→ℕ),StrictMono ψ→∀ R>0,
      ¬TendstoUniformlyOn (fun n=>fderiv ℝ (obs (ψ n)))
        (fun _ : P=>(0:P→L[ℝ](ℝ×V))) atTop (ball (0:P) R∩{z : P|z.1<0}) :=
  L.actual_singular_zero_depth_same_native_limit_and_original_observed_layer
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd hO hK hKO hι hFill hImm c hc hEc hSing

#print axioms native_planar_superharmonic_no_strict_interior_minimum_raw
#print axioms actual_singular_original_zero_depth_whole_native_layer_raw
