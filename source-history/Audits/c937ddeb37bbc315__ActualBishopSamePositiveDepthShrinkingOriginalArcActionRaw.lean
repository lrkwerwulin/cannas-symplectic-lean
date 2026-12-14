import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthShrinkingArcContactAction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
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
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}

theorem actual_same_original_positive_depth_shrinking_arc_contact_action_raw
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W),∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let e := fun n (t : ℝ)=>nativeCayleyDiskChart r (S.scale (m n))
        (nativeCayleyRadialDir (S.center (m n))) ((0,t):P)
      let u := fun n=>F.projection (m n+S.tail)
      let αe := fun n t=>Form.eval₁ α (u n (e n t)) (mfderiv IR IE (u n∘e n) t (1:ℝ))
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let a := fun z=>(Q (g z)).1
      let action := fun n=>∫ t in -ε..ε,αe n t
      StrictMono (fun n=>m n+S.tail) ∧
      EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z))
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      (∀ n,Injective (e n) ∧ MapsTo (e n) univ (nativeRoundBoundary r)) ∧
      Tendsto action atTop (𝓝 (∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS)) ∧
      0<2*ε*η ∧ 2*ε*η≤(∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS) ∧
      ∀ δ>0,∀ᶠ n in atTop,
        (∀ s∈Icc (-ε) ε,∀ t∈Icc (-ε) ε,dist (e n s) (e n t)<δ) ∧
        (∀ t∈Icc (-ε) ε,η≤αe n t) ∧ 2*ε*η≤action n := by
  obtain ⟨R,hR,n₀,ψ,g,_Dg,ε,hε,hεR,η,hη,_hG,hOrig,hSame,hScale,hArc,hT,hLim,hEv⟩ :=
    B.actual_same_positive_depth_shrinking_original_seam_arcs_positive_contact_action hr hj hEmb hInj
      hα hX hJ hJJ hJs hStrict hd
  refine ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hOrig,hSame,(fun n=>⟨(hArc n).1,(hArc n).2.1⟩),
    hT,by positivity,hLim,?_⟩
  intro δ hδ
  have hF : 0<4*ε := by positivity
  filter_upwards [hEv,hScale.eventually (Iio_mem_nhds (div_pos hδ hF))] with n hn hd₀
  refine ⟨?_,hn⟩
  intro s hs t ht
  have hd₁ : 4*ε*S.scale (σ (L.τ (ψ n+n₀)))<δ :=
    (by simpa only [mul_comm] using (lt_div_iff₀ hF).mp hd₀)
  exact ((hArc n).2.2.1 s hs t ht).trans_lt hd₁

#print axioms actual_same_original_positive_depth_shrinking_arc_contact_action_raw
