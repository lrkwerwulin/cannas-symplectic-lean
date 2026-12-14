import CannasHarness.Chapter11HoferNativeBishopZeroDepthActualRegularSeam

/-! Literal raw audit of the regular compact filling condition,
same original indices, real observation, fixed vertical height gap,
and the actual signed seam and outward jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold Bundle Metric Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
omit [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V] in
theorem actual_zero_depth_same_original_centers_and_height_deficits_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (hd : L.d=0) :
    let k := fun n=>σ (L.τ n)
    Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (S.scale (k n)) (S.center (k n))) atTop (𝓝 (0:P)) ∧
    Tendsto (fun n=>F.boundaryHeight (k n+S.tail)-F.height (k n+S.tail) (S.center (k n))) atTop (𝓝 0) :=
  L.actual_zero_depth_moving_original_center_converges_to_seam_and_height hd

variable [T2Space M]

theorem actual_zero_depth_original_regular_filling_lift_signed_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (he : Module.finrank ℝ E=3) (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : L.d=0)
    {O : Set P} (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hFill : InjOn ι K) (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (c : P) (hc : c∈K) (hEc : ι c=L.v 0)
    (hReg : c∈O ∧ ∃ v : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c v)≠0) :
    let f := fun n=>
      let k := σ (L.τ n)
      let T := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k))
      F.filling (k+S.tail) (T 0)
    (∀ n,f n∈K) ∧
    Tendsto f atTop (𝓝[K] c) ∧
    ∃ B : NativeBishopActualRegularOriginWindow L O,B.c=c ∧ (∃ R>0,R<B.R ∧ ∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      let γ := R/128
      let Q := B.originChart
      let a := fun z=>(Q (g z)).1
      let u := fun z=>(Q (g z)).2
      let w := fun z=>((Q (g z)).1,j (Q (g z)).2)
      let k := fun n=>ψ n+n₀
      let m := fun n=>σ (L.τ (k n))
      let Z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (m n)) (S.center (m n))
      let T := fun n=>nativeCayleyDiskChart r (S.scale (m n)) (nativeCayleyRadialDir (S.center (m n)))
      let aS := fderiv ℝ a (0:P) domainS
      let uT := mfderiv IP IE u (0:P) domainT
      let ν := fun n=>fderiv ℝ (fun z=>F.height (m n+S.tail) (T n z)-(F.boundaryHeight (m n+S.tail)-A)) (0:P) domainS
      let out := fun n=>fderiv ℝ (F.height (m n+S.tail)) (T n 0) (r⁻¹ • T n 0)
      NativeHoferCRFixedWindowC1Limit (0:P) γ (closedBall (0:W) B.δ) B.speed.toNNReal
        (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg ∧
      StrictMono (fun n=>m n+S.tail) ∧
      ContMDiffOn IP IC 1 (fun z=>Q (g z)) (ball (0:P) γ) ∧
      EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z)) (closedBall (0:P) γ∩{z : P|z.1≤0}) ∧
      (∀ n,(Z n).1<0 ∧ T n (Z n)=S.center (m n)) ∧
      Tendsto Z atTop (𝓝 (0:P)) ∧
      (∀ᶠ n in atTop,Z n∈ball (0:P) γ∩{z : P|z.1<0}) ∧
      Tendsto (fun n=>F.boundaryHeight (m n+S.tail)-F.height (m n+S.tail) (S.center (m n))) atTop (𝓝 0) ∧
      Tendsto (fun n=>fderiv ℝ (fun z=>(F.height (m n+S.tail) (T n z)-(F.boundaryHeight (m n+S.tail)-A),
        j (F.projection (m n+S.tail) (T n z)))) (Z n))
        atTop (𝓝 (fderiv ℝ w (0:P))) ∧
      (1/16:ℝ)≤‖fderiv ℝ w (0:P)‖ ∧
      (∀ ε>0,∃ t∈Ioo (0:ℝ) ε,
        let x : P := (-t,0)
        x∈ball (0:P) γ∩{z : P|z.1<0} ∧
        (1/32:ℝ)<‖fderiv ℝ L.g x‖ ∧ 0<A-(L.g x).1 ∧
        ∃ e>0,∀ᶠ n in atTop,e≤F.boundaryHeight (m n+S.tail)-F.height (m n+S.tail) (T n x)) ∧
      a 0=A ∧ u 0=ι B.c ∧ CylindricalCRAt α X (J (u 0)) u a (0:P) ∧
      fderiv ℝ a (0:P) domainT=0 ∧
      0<aS ∧ aS=Form.eval₁ α (u 0) uT ∧
      uT=aS • (show E from X.atPoint (u 0))+J (u 0) (mfderiv IP IE u (0:P) domainS) ∧
      Tendsto ν atTop (𝓝 aS) ∧ Tendsto out atTop atTop ∧
      ∃ η>0,η≤aS ∧ ∀ᶠ n in atTop,(T n 0).1^2+(T n 0).2^2=r^2 ∧ η≤ν n ∧ η/(S.scale (m n))≤out n) :=
  L.actual_zero_depth_regular_filling_parameter_has_verified_original_seam he hr hj hEmb hInj hα hX hJ hJJ hJs hStrict
    hd hO hK hKO hι hFill hImm c hc hEc hReg

#print axioms actual_zero_depth_same_original_centers_and_height_deficits_raw
#print axioms actual_zero_depth_original_regular_filling_lift_signed_raw
