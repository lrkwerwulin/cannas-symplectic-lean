import CannasHarness.Chapter11HoferNativeBishopSamePositiveOriginActualImmersedArc

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16500000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}

theorem actual_positive_depth_same_native_local_immersed_filling_arc_raw
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hι : ContMDiffOn IP IE ∞ ι U) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let u := fun z=>(Q (g z)).2
      let w := fun t : ℝ=>B.c+(g ((0,t):P)).1
      NativeHoferCRFixedWindowC1Limit (0:P) (R/128) (closedBall (0:W) B.δ) B.speed.toNNReal
        (fun n=>nativeHoferEvenOddExtension (fun z=>Q.symm (L.trueOriginCayleyRows (n+n₀) z))) ψ g Dg ∧
      StrictMono (fun n=>σ (L.τ (ψ n+n₀))+S.tail) ∧
      EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z)) (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      mfderiv IP IE u (0:P) domainT=mfderiv IP IE ι (w 0) (fderiv ℝ w 0 1) ∧
      ∃ ε>0,ε≤R/128 ∧ ContDiffOn ℝ 1 w (ball (0:ℝ) ε) ∧
        ∀ t∈ball (0:ℝ) ε,w t∈K ∧ Q (g ((0,t):P))=(A,ι (w t)) ∧
          L.v ((0,t):P)=ι (w t) ∧ fderiv ℝ w t 1≠0 := by
  obtain ⟨R,hR,n₀,ψ,g,Dg,hG,hMono,_hU,hEq,_hPos,hJet,hArc⟩ :=
    B.actual_same_positive_depth_origin_has_true_immersed_filling_arc hr hj hEmb hInj hα hX
      hJ hJJ hJs hStrict hd hK hU hKU hι
  exact ⟨R,hR,n₀,ψ,g,Dg,hG,hMono,hEq,hJet,hArc⟩

#print axioms actual_positive_depth_same_native_local_immersed_filling_arc_raw
