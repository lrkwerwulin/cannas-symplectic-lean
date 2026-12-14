import CannasHarness.Chapter11HoferNativeBishopActualReflectedOriginPositiveSlope

/-! The regular origin of the same reflected C¹ limit has a genuine
immersed real trace in the original compact filling parameter set,
not just a regular base point or a nonzero abstract chart jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_origin_real_filling_parameter_trace_is_locally_immersed
    (B : NativeBishopActualRegularOriginWindow L U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) (hι : ContMDiffOn IP IE ∞ ι U)
    {γ : ℝ} (hγ : 0<γ) (hγR : γ≤B.R) {n₀ : ℕ} {ψ : ℕ→ℕ} {g : P→W} {Dg : P→P→L[ℝ]W}
    (hG : NativeHoferCRFixedWindowC1Limit (0:P) γ (closedBall (0:W) B.δ) B.speed.toNNReal
      (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg)
    (hNative : ContMDiffOn IP IC 1 (fun z=>B.originChart (g z)) (ball (0:P) γ))
    (hExact : EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
      (closedBall (0:P) γ∩nativeBishopClosedCayleyLeft))
    (hPos : 0<Form.eval₁ α (B.originChart (g 0)).2
      (mfderiv IP IE (fun z=>(B.originChart (g z)).2) (0:P) domainT)) :
    let w := fun t : ℝ=>B.c+(g ((0,t):P)).1
    let u := fun z=>(B.originChart (g z)).2
    ∃ ε>0,ε≤γ ∧ ContDiffOn ℝ 1 w (ball (0:ℝ) ε) ∧
      (∀ t∈ball (0:ℝ) ε,w t∈K ∧
        B.originChart (g ((0,t):P))=(A,ι (w t)) ∧
        L.v ((0,t):P)=ι (w t) ∧ fderiv ℝ w t 1≠0) ∧
      mfderiv IP IE u (0:P) domainT=mfderiv IP IE ι (w 0) (fderiv ℝ w 0 1) := by
  let l := fun t : ℝ=>((0,t):P)
  let w := fun t=>B.c+(g (l t)).1
  let Q := B.originChart
  let u := fun z=>(Q (g z)).2
  let m := fun n=>ψ n+n₀
  let f := fun n=>nativeHoferEvenOddExtension (B.originCoordinates (m n))
  let Ω := ball (0:ℝ) γ
  have hM : StrictMono m := fun _ _ h=>Nat.add_lt_add_right (hG.strict_subsequence h) _
  have hLate := hM.tendsto_atTop.eventually B.eventual_original
  have hl : ContDiff ℝ ∞ l := contDiff_const.prodMk contDiff_id
  have hlΩ (t : ℝ) (ht : t∈Ω) : l t∈ball (0:P) γ := by
    rw [mem_ball_zero_iff] at ht ⊢
    simpa only [l,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg t)] using ht
  have hW : ContDiffOn ℝ 1 w Ω :=
    contDiffOn_const.add ((hG.c1.fst).comp ((hl.of_le (by simp)).contDiffOn) hlΩ)
  have hTrace (t : ℝ) (ht : t∈Ω) :
      w t∈K ∧ Q (g (l t))=(A,ι (w t)) ∧ L.v (l t)=ι (w t) := by
    let z := l t
    have hz : z∈ball (0:P) γ := hlΩ t ht
    have hzB : z∈closedBall (0:P) B.R := ball_subset_closedBall (ball_subset_ball hγR hz)
    have hz₀ : z.1=0 := rfl
    let rLab := fun n=>L.trueOriginCayleyFilling (m n) z
    have hF := hG.values_uniform.tendsto_at (ball_subset_closedBall hz)
    have hId : ∀ᶠ n in atTop, rLab n∈K ∧ f n z=(rLab n-B.c,0) := by
      filter_upwards [hLate] with n hn
      have hN := hn.2 z hzB hz₀
      exact ⟨hN.1,(native_hofer_even_odd_left _ hz₀.le).trans hN.2.2⟩
    have hEval : Continuous (fun y : W=>B.c+y.1) := continuous_const.add continuous_fst
    have hPar : Tendsto (fun n=>B.c+(f n z).1) atTop (𝓝 (w t)) := (hEval.tendsto _).comp hF
    have hp : Tendsto rLab atTop (𝓝 (w t)) := hPar.congr' (hId.mono (fun n hn=>by
      rw [hn.2]
      change B.c+(rLab n-B.c)=rLab n
      abel))
    have hwK : w t∈K := hK.isClosed.mem_of_tendsto hp (hId.mono (fun n hn=>hn.1))
    have hReal : (g z).2=0 := tendsto_nhds_unique ((continuous_snd.tendsto (g z)).comp hF)
      (tendsto_const_nhds.congr' (hId.mono (fun n hn=>(congrArg Prod.snd hn.2).symm)))
    have hgS : g z∈ball (0:W) B.s :=
      closedBall_subset_ball B.δ_lt (hG.values_in_range (ball_subset_closedBall hz))
    have hP : (g z).1∈ball (0:P) B.s :=
      mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt (mem_ball_zero_iff.mp hgS))
    have hPair : ((g z).1,0)=g z := Prod.ext rfl hReal.symm
    have hSlice : Q (g z)=(A,ι (w t)) := hPair ▸ B.actual_slice (g z).1 hP
    have hU' : L.v z=ι (w t) :=
      (congrArg Prod.snd (hExact ⟨ball_subset_closedBall hz,hz₀.le⟩)).symm.trans (congrArg Prod.snd hSlice)
    exact ⟨hwK,hSlice,hU'⟩
  have hZ : (0:ℝ)∈Ω := mem_ball_self hγ
  have hz : (0:P)∈ball (0:P) γ := mem_ball_self hγ
  have hlD : HasDerivAt l domainT (0:ℝ) := by
    simpa [l,domainT] using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
  have hu : MDifferentiableAt IP IE u (l 0) :=
    ((hNative (0:P) hz).contMDiffAt (isOpen_ball.mem_nhds hz)).snd.mdifferentiableAt one_ne_zero
  have hw : DifferentiableAt ℝ w (0:ℝ) :=
    ((hW 0 hZ).contDiffAt (isOpen_ball.mem_nhds hZ)).differentiableAt one_ne_zero
  have hwI : w 0∈U := hKU (hTrace 0 hZ).1
  have hi : MDifferentiableAt IP IE ι (w 0) :=
    ((hι (w 0) hwI).contMDiffAt (hU.mem_nhds hwI)).mdifferentiableAt (by simp)
  have hEq : (u∘l)=ᶠ[𝓝 (0:ℝ)] (ι∘w) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hZ)
      (fun t ht=>congrArg Prod.snd (hTrace t ht).2.1)
  have hJet := hEq.mfderiv_eq (I:=IR) (I':=IE)
  rw [mfderiv_comp (0:ℝ) hu hlD.differentiableAt.mdifferentiableAt,
    mfderiv_comp (0:ℝ) hi hw.mdifferentiableAt,hlD.hasFDerivAt.hasMFDerivAt.mfderiv, mfderiv_eq_fderiv] at hJet
  have hT : mfderiv IP IE u (0:P) domainT=mfderiv IP IE ι (w 0) (fderiv ℝ w 0 1) := by
    have hJet₁ := DFunLike.congr_fun hJet (1:ℝ)
    change mfderiv IP IE u (0:P) ((ContinuousLinearMap.toSpanSingleton ℝ domainT) (1:ℝ))=
      mfderiv IP IE ι (w 0) (fderiv ℝ w 0 1) at hJet₁
    rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hJet₁
    exact hJet₁
  have hNZ : fderiv ℝ w 0 1≠0 := by
    intro h
    have hh : mfderiv IP IE u 0 domainT=0 := by rw [hT,h,map_zero]
    have hα0 := hPos
    change 0<Form.eval₁ α (u 0) (mfderiv IP IE u 0 domainT) at hα0
    rw [hh] at hα0
    change 0<(α (u 0)) (![0]:Fin 1→E) at hα0
    rw [(α (u 0)).map_coord_zero 0 (show (![0]:Fin 1→E) 0=0 from rfl)] at hα0
    exact (lt_irrefl (0:ℝ)) hα0
  let D := fun t : ℝ=>fderiv ℝ w t 1
  have hDC : ContinuousOn D Ω :=
    (hW.continuousOn_fderiv_of_isOpen isOpen_ball (by rfl)).clm_apply continuousOn_const
  have hN : D ⁻¹' ({0}:Set P)ᶜ∈𝓝 (0:ℝ) :=
    ((hDC 0 hZ).continuousAt (isOpen_ball.mem_nhds hZ)).preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (show D 0∈({0}:Set P)ᶜ from hNZ))
  obtain ⟨ε,hε,hNe⟩ := Metric.mem_nhds_iff.mp hN
  let ε₀ := min ε γ
  have hε₀ : 0<ε₀ := lt_min hε hγ
  have hin : ball (0:ℝ) ε₀⊆Ω := ball_subset_ball (min_le_right _ _)
  refine ⟨ε₀,hε₀,min_le_right _ _,hW.mono hin,?_,hT⟩
  intro t ht
  obtain ⟨h1,h2,h3⟩ := hTrace t (hin ht)
  exact ⟨h1,h2,h3,hNe (ball_subset_ball (min_le_left _ _) ht)⟩

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_origin_real_filling_parameter_trace_is_locally_immersed
end CannasHarness.Smooth.Ch11HoferNativeBubble
